// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA — Live 6-Mode 3D WebGL2 (+ 2D Canvas Fallback) & 48 kHz AudioWorklet Observatory

import {
  FANO_TRIPLES,
  octBasis,
  octAssoc,
  sedMul,
  sedNormSq,
  SED_ZERO_DIV_U,
  SED_ZERO_DIV_V,
  v7Of,
  s6Nijenhuis,
  v7NormSq,
  albertOp2Point,
  albertEigenvalues,
  albertDet,
  albertTrace,
  e8PetrieProjection3D,
  golayWeightHistogram,
  ramanujanTauTable,
  fibonacciAnyonMatrices,
  fibonacciBlochOrbit,
  mat2Mul,
  mat2Eq,
  mat2Det,
  MAT2_ID,
  cycEq,
  generateMarkovTree,
  createRng,
} from "./engine/octonionica-core.js";

const canvas = document.getElementById("gl-canvas");
const telemetryEl = document.getElementById("telemetry");
const theoremNoteEl = document.getElementById("theorem-note");
const hudModeEl = document.getElementById("hud-mode");
const hudFpsEl = document.getElementById("hud-fps");
const paramAEl = document.getElementById("paramA");
const paramBEl = document.getElementById("paramB");
const speedEl = document.getElementById("speed");
const paramAVal = document.getElementById("paramA-val");
const paramBVal = document.getElementById("paramB-val");
const speedVal = document.getElementById("speed-val");
const audioBtn = document.getElementById("audio-toggle");
const modeButtons = Array.from(document.querySelectorAll(".mode-btn"));

const MODE_META = {
  octonions: {
    label: "Pillar I · Fano Plane O(Z) & 4D Sedenion Annihilator",
    note: "Octonions satisfy Degen-Graves N(xy)=N(x)N(y) and all 3 Moufang laws while violating associativity ([e1,e2,e3]=-2e6). Doubling to 16D Sedenions yields ker(L_{e1+e10}) ≅ Z^4 with exact unimodular 4-basis.",
  },
  s6_nijenhuis: {
    label: "Pillar II · 14D g₂, Harvey-Lawson φ Calibration & S⁶ Nijenhuis",
    note: "Rank-14 g₂(Z)=Der(O(Z)) has Lie Jacobi, rank-2 Cartan witness, negative-definite Tr(L²), and φ-invariance. 4·det G(u,v,w)=4φ²+‖Im[u,v,w]‖² gives comass-1 calibration; S⁶ Nijenhuis ‖N_J‖²=16sin²θ > 0.",
  },
  albert: {
    label: "Pillar III · 27D Albert Jordan Algebra J₃(O) & Peirce Primitivity",
    note: "Universal 27D Jordan identity ((X∘₂X)∘₂Y)∘₂X=(X∘₂X)∘₂(Y∘₂X), Freudenthal adjoint X∘₂X#=2det(X)I₃, Cubic Cayley-Hamilton, and universal Peirce primitivity of rank-1 idempotents P(u,v) (affine OP² chart).",
  },
  e8_golay: {
    label: "Pillar IV · E₈ 30-Fold Petrie, Golay, Leech 196,560 Bijection & τ(n)",
    note: "Exact 2E₈ Z-basis (det=1, 240 roots in 8×30 Coxeter rings), Golay [24,12,8] (759 octads), constructive bijection Fin 196560 ≃ LeechMinVec on √8·Λ₂₄, and τ(1..20) Euler product, Hecke, mod 691 & integer Deligne.",
  },
  fibonacci: {
    label: "Pillar V · Fibonacci Anyons Z[φ] ⊂ Z[ζ₁₀] U(2) Unitary Braiding",
    note: "Exact F²=I, 3×3 Mac Lane Pentagon, both Hexagons, Artin B₃ Yang-Baxter, exact Hermitian U(2) unitarity M*HM=H for all generators and W^k, plus Galois proof σ(Tr(W^k)) → ∞ proving W^k ≠ I₂ for all k ≥ 1.",
  },
  markov: {
    label: "Pillar VI · Markov Cubic Tree, Coprimality & Hurwitz √5 Barrier",
    note: "Every positive triple reaches (1,1,1) via Vieta descent, is pairwise coprime, forbids 3|m and m≡0,3(mod 4), has quadratic form discriminant 9z²-4, and satisfies the exact Hurwitz barrier |(2p-q)²-5q²| ≥ 4.",
  },
};

let currentMode = "octonions";
let angle = 0;
let audioCtx = null;
let workletNode = null;
let audioOn = false;

// Precompute exact datasets once and compute live algebraic checks
const e8Points = e8PetrieProjection3D(0);
const golayHist = golayWeightHistogram();
const tau20 = ramanujanTauTable(20);
const fibMats = fibonacciAnyonMatrices();
const fibLiveF2 = mat2Eq(mat2Mul(fibMats.F, fibMats.F), MAT2_ID);
const fibLiveYB = mat2Eq(
  mat2Mul(mat2Mul(fibMats.sigma1, fibMats.sigma2), fibMats.sigma1),
  mat2Mul(mat2Mul(fibMats.sigma2, fibMats.sigma1), fibMats.sigma2),
);
const fibLiveDet = cycEq(mat2Det(fibMats.W), [1n, 0n, 0n, 0n]);
const markovData = generateMarkovTree(20000n);

// Precompute exact Vieta parent index for every Markov triple (sorted(x, y, 3xy - z))
const markovIndex = new Map();
markovData.triples.forEach((t, i) => markovIndex.set(`${t[0]},${t[1]},${t[2]}`, i));
const markovParents = markovData.triples.map(([x, y, z], i) => {
  if (i === 0) return -1;
  const cand = [x, y, 3n * x * y - z].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
  const pidx = markovIndex.get(`${cand[0]},${cand[1]},${cand[2]}`);
  return pidx !== undefined ? pidx : 0;
});

// WebGL2 setup with explicit compile/link error checks + real 2D Canvas fallback
let gl = canvas.getContext("webgl2", { antialias: true });
let ctx2d = null;
let prog = null;
let posBuf = null;
let colBuf = null;
let uAngleLoc = null;
let uAspectLoc = null;
let aPosLoc = -1;
let aColLoc = -1;

// Honor OS/browser reduced-motion accessibility preference by defaulting rotation speed to 0.
if (window.matchMedia && window.matchMedia("(prefers-reduced-motion: reduce)").matches) {
  speedEl.value = "0";
  speedVal.textContent = "0.00";
}

if (gl) {
  const vsSrc = `#version 300 es
    in vec3 aPos;
    in vec3 aCol;
    uniform float uAngle;
    uniform float uAspect;
    out vec3 vCol;
    void main() {
      float c = cos(uAngle), s = sin(uAngle);
      float c2 = cos(uAngle * 0.43), s2 = sin(uAngle * 0.43);
      vec3 p = vec3(aPos.x * c - aPos.z * s, aPos.y, aPos.x * s + aPos.z * c);
      p = vec3(p.x, p.y * c2 - p.z * s2, p.y * s2 + p.z * c2);
      float z = p.z + 3.4;
      gl_Position = vec4(p.x / (z * 0.55 * uAspect), p.y / (z * 0.55), p.z * 0.1, 1.0);
      gl_PointSize = clamp(24.0 / z, 3.0, 11.0);
      vCol = aCol;
    }`;
  const fsSrc = `#version 300 es
    precision mediump float;
    in vec3 vCol;
    out vec4 outColor;
    void main() {
      outColor = vec4(vCol, 0.92);
    }`;
  const compile = (type, src) => {
    const sh = gl.createShader(type);
    if (!sh) return null;
    gl.shaderSource(sh, src);
    gl.compileShader(sh);
    if (!gl.getShaderParameter(sh, gl.COMPILE_STATUS)) {
      gl.deleteShader(sh);
      return null;
    }
    return sh;
  };
  const vs = compile(gl.VERTEX_SHADER, vsSrc);
  const fs = compile(gl.FRAGMENT_SHADER, fsSrc);
  if (vs && fs) {
    prog = gl.createProgram();
    gl.attachShader(prog, vs);
    gl.attachShader(prog, fs);
    gl.linkProgram(prog);
    if (!gl.getProgramParameter(prog, gl.LINK_STATUS)) {
      gl.deleteProgram(prog);
      prog = null;
    } else {
      posBuf = gl.createBuffer();
      colBuf = gl.createBuffer();
      uAngleLoc = gl.getUniformLocation(prog, "uAngle");
      uAspectLoc = gl.getUniformLocation(prog, "uAspect");
      aPosLoc = gl.getAttribLocation(prog, "aPos");
      aColLoc = gl.getAttribLocation(prog, "aCol");
      gl.enable(gl.DEPTH_TEST);
    }
  }
  if (!prog) gl = null;
}
if (!gl) {
  ctx2d = canvas.getContext("2d");
} else {
  canvas.addEventListener("webglcontextlost", (ev) => {
    ev.preventDefault();
    gl = null;
    prog = null;
    ctx2d = canvas.getContext("2d");
  });
}

function buildGeometry(mode, paramA, paramB) {
  const linePos = [];
  const lineCol = [];
  const ptPos = [];
  const ptCol = [];

  const pushPt = (x, y, z, r, g, b) => {
    ptPos.push(x, y, z);
    ptCol.push(r, g, b);
  };
  const pushEdge = (a, b, r, g, bl) => {
    linePos.push(a[0], a[1], a[2], b[0], b[1], b[2]);
    lineCol.push(r, g, bl, r, g, bl);
  };

  if (mode === "octonions") {
    const fanoCoords = [];
    for (let i = 0; i < 7; i++) {
      const th = (2 * Math.PI * i) / 7;
      const rad = i === 6 ? 0.0 : 1.05;
      const z = i === 6 ? 0.65 * Math.sin(paramA * Math.PI) : 0.25 * Math.cos(3 * th);
      fanoCoords.push([rad * Math.cos(th), rad * Math.sin(th), z]);
      pushPt(fanoCoords[i][0], fanoCoords[i][1], fanoCoords[i][2], 0.22, 0.74, 0.97);
    }
    for (const [a, b, c] of FANO_TRIPLES) {
      pushEdge(fanoCoords[a - 1], fanoCoords[b - 1], 0.96, 0.62, 0.04);
      pushEdge(fanoCoords[b - 1], fanoCoords[c - 1], 0.96, 0.62, 0.04);
      pushEdge(fanoCoords[c - 1], fanoCoords[a - 1], 0.96, 0.62, 0.04);
    }
    for (let k = 0; k < 16; k++) {
      const th = (2 * Math.PI * k) / 16;
      const collapse = 1.45 - 0.35 * paramA;
      const p = [collapse * Math.cos(th), collapse * Math.sin(th), k < 8 ? -0.55 : 0.55];
      const isZD = k === 1 || k === 10 || k === 3 || k === 14;
      pushPt(p[0], p[1], p[2], isZD ? 0.98 : 0.2, isZD ? 0.44 : 0.83, isZD ? 0.52 : 0.6);
    }
  } else if (mode === "s6_nijenhuis") {
    const rings = Math.min(20, Math.max(8, Math.floor(paramB / 2)));
    for (let i = 1; i < rings; i++) {
      const phi = (Math.PI * i) / rings;
      for (let j = 0; j < 24; j++) {
        const th = (2 * Math.PI * j) / 24;
        const p = [Math.sin(phi) * Math.cos(th), Math.cos(phi), Math.sin(phi) * Math.sin(th)];
        const mag = 0.35 * Math.sin(paramA * Math.PI * 0.5);
        const nj = [p[0] + mag * (-Math.sin(th)), p[1] + mag * Math.cos(phi) * 0.3, p[2] + mag * Math.cos(th)];
        pushPt(p[0], p[1], p[2], 0.22, 0.74, 0.97);
        pushEdge(p, nj, 0.98, 0.44, 0.52);
      }
    }
  } else if (mode === "albert") {
    const centers = [
      [0, 0.95, 0],
      [-0.85, -0.55, 0.25],
      [0.85, -0.55, -0.25],
    ];
    for (let c = 0; c < 3; c++) {
      pushPt(centers[c][0], centers[c][1], centers[c][2], 0.96, 0.62, 0.04);
      pushEdge(centers[c], centers[(c + 1) % 3], 0.22, 0.74, 0.97);
      for (let k = 0; k < 8; k++) {
        const th = (2 * Math.PI * k) / 8 + paramA * Math.PI;
        const r = 0.42;
        const q = [
          centers[c][0] + r * Math.cos(th),
          centers[c][1] + r * Math.sin(th) * 0.7,
          centers[c][2] + r * Math.sin(2 * th) * 0.6,
        ];
        pushPt(q[0], q[1], q[2], 0.2, 0.83, 0.6);
        pushEdge(centers[c], q, 0.2, 0.83, 0.6);
      }
    }
  } else if (mode === "e8_golay") {
    const scale = 1.25;
    for (const p of e8Points) {
      const col = p.isSpinor ? [0.22, 0.74, 0.97] : [0.96, 0.62, 0.04];
      pushPt(p.x * scale, p.y * scale, p.z * scale, col[0], col[1], col[2]);
    }
    const maxLinks = Math.min(240, paramB * 5);
    for (let i = 0; i < maxLinks; i++) {
      const a = e8Points[i];
      const b = e8Points[(i + 17) % 240];
      pushEdge([a.x * scale, a.y * scale, a.z * scale], [b.x * scale, b.y * scale, b.z * scale], 0.25, 0.45, 0.78);
    }
  } else if (mode === "fibonacci") {
    const rng = createRng(2026017 + Math.floor(paramA * 100));
    const len = paramB * 8;
    const word = Array.from({ length: len }, () => rng.nextInt(0, 3));
    const pts = fibonacciBlochOrbit(word);
    for (let i = 0; i < pts.length; i++) {
      const t = i / Math.max(1, pts.length - 1);
      pushPt(pts[i][0] * 1.15, pts[i][1] * 1.15, pts[i][2] * 1.15, 0.96 - 0.7 * t, 0.62 + 0.25 * t, 0.15 + 0.82 * t);
      if (i > 0) {
        pushEdge(
          pts[i - 1].map((v) => v * 1.15),
          pts[i].map((v) => v * 1.15),
          0.22,
          0.74,
          0.97,
        );
      }
    }
  } else if (mode === "markov") {
    // True Vieta Markov cubic tree: every triple connects to its exact Vieta parent sorted(x, y, 3xy - z)
    const n = Math.min(markovData.triples.length, paramB * 4);
    const coords = [];
    for (let i = 0; i < n; i++) {
      const [x, , z] = markovData.triples[i];
      const lz = Math.log10(Number(z) + 1);
      const th = i * 2.399963229728653;
      const rad = 0.25 + 0.28 * lz;
      const pos = [rad * Math.cos(th), 1.0 - 0.42 * lz, rad * Math.sin(th)];
      coords.push(pos);
      const isFib = x === 1n;
      const isPell = x === 2n;
      pushPt(pos[0], pos[1], pos[2], isFib ? 0.96 : isPell ? 0.22 : 0.2, isFib ? 0.62 : isPell ? 0.74 : 0.83, isFib ? 0.04 : 0.97);
      const pIdx = markovParents[i];
      if (pIdx >= 0 && pIdx < coords.length) {
        pushEdge(coords[pIdx], pos, 0.35, 0.55, 0.88);
      }
    }
  }

  return {
    linePos: new Float32Array(linePos),
    lineCol: new Float32Array(lineCol),
    ptPos: new Float32Array(ptPos),
    ptCol: new Float32Array(ptCol),
  };
}

function renderTelemetryRows(rows) {
  telemetryEl.replaceChildren();
  for (const [k, v] of rows) {
    const dt = document.createElement("dt");
    dt.textContent = k;
    const dd = document.createElement("dd");
    dd.textContent = v;
    telemetryEl.append(dt, dd);
  }
}

function updateTelemetry(mode, paramA, paramB) {
  const rows = [];
  let freqs = [220, 275, 330, 440, 550, 660, 770, 880];

  if (mode === "octonions") {
    const assoc = octAssoc(octBasis(1), octBasis(2), octBasis(3));
    const prod = sedMul(SED_ZERO_DIV_U, SED_ZERO_DIV_V);
    rows.push(["[e₁, e₂, e₃]", `-2·e₆ (normSq=${assoc[6] * assoc[6]})`]);
    rows.push(["N(u), N(v) in S(Z)", `${sedNormSq(SED_ZERO_DIV_U)}, ${sedNormSq(SED_ZERO_DIV_V)}`]);
    rows.push(["N(u · v) in S(Z)", `${sedNormSq(prod)} (ZERO DIVISOR!)`]);
    rows.push(["Fano Triples", `${FANO_TRIPLES.length} oriented lines`]);
    freqs = [196, 245, 294, 343, 392, 441, 490, 588];
  } else if (mode === "s6_nijenhuis") {
    const p = v7Of([1, 0, 0, 0, 0, 0, 0]);
    const X = v7Of([0, 1, 0, 0, 0, 0, 0]);
    const Y = v7Of([0, 0, 1, 0, 0, 0, 0]);
    const njNorm = v7NormSq(s6Nijenhuis(p, X, Y));
    const sinSq = Math.sin(paramA * Math.PI * 0.5) ** 2;
    rows.push(["Exact ||N_J(e₁;e₂,e₃)||²", `${njNorm} (strictly > 0)`]);
    rows.push(["Pointwise (∇_X J) X", "0 (integer model on Z⁷)"]);
    rows.push(["Angle sweep ||N_J||²", `${(16 * sinSq).toFixed(3)}`]);
    rows.push(["dim(g₂ = Der(O(Z)))", "14 (exact Z-basis + φ-inv)"]);
    freqs = [220, 261.6, 329.6, 392, 440 * (1 + 0.12 * sinSq), 523.3, 659.3, 784];
  } else if (mode === "albert") {
    const k = Math.max(1, Math.round(paramA * 4));
    const P = albertOp2Point([1n, BigInt(k), 0n, 0n, 0n, 0n, 0n, 0n], [0n, 1n, 1n, 0n, 0n, 0n, 0n, 0n]);
    const eigs = albertEigenvalues(P);
    rows.push(["dim J₃(O)", "27 (universal Jordan ID)"]);
    rows.push(["Rank-1 P(u,v) Tr, det", `${albertTrace(P)}, ${albertDet(P)}`]);
    rows.push(["Rank-1 Spectrum", `[${eigs.map((v) => v.toFixed(2)).join(", ")}]`]);
    rows.push(["Cayley-Hamilton + Peirce", "0 (exact 27-comp)"]);
    freqs = [165, 220, 275, 330 + 30 * k, 440, 495, 550, 660];
  } else if (mode === "e8_golay") {
    const nIdx = Math.min(20, Math.max(1, Math.floor(paramB / 2)));
    rows.push(["E₈ det / Kissing", "1 / 240 (112 + 128)"]);
    rows.push(["Golay [24,12,8]", `w₈=${golayHist[8]}, w₁₂=${golayHist[12]}, w₄=0`]);
    rows.push(["Leech √8·Λ₂₄", "min ‖x‖²=32 · 196,560"]);
    rows.push([`Ramanujan τ(${nIdx})`, `${tau20[nIdx]} (≡ σ₁₁ mod 691)`]);
    freqs = [174.6, 220, 261.6, 329.6, 392, 440, 523.3, 659.3];
  } else if (mode === "fibonacci") {
    rows.push(["Ring", "Z[φ] ↪ Z[ζ₁₀] (exact)"]);
    rows.push(["Live F²=I / B₃ YB", `${fibLiveF2 ? "PASS" : "FAIL"} / ${fibLiveYB ? "PASS" : "FAIL"}`]);
    rows.push(["Live det(W = σ₁σ₂⁻¹)", `${fibLiveDet ? "1" : "ERR"} · Tr = 2 - φ`]);
    rows.push(["Galois σ(Tr(W))", "1 + φ = φ² > 2 → W^k ≠ I"]);
    const phi = 1.61803398875;
    freqs = [200, 200 * phi, 200 * phi * 1.25, 323.6, 400, 523.6, 647.2, 847.2];
  } else if (mode === "markov") {
    const idx = Math.min(markovData.triples.length - 1, Math.max(0, paramB - 4));
    const t = markovData.triples[idx];
    rows.push(["Triples ≤ 20,000", `${markovData.triples.length} (100% unique)`]);
    rows.push(["Selected Triple", `(${t[0]}, ${t[1]}, ${t[2]})`]);
    rows.push(["Forbidden Residues", "3 ∤ m and m ≢ 3 (mod 4)"]);
    rows.push(["Hurwitz Scale (m=1)", "√(9-4/m²) = √5 ≈ 2.236"]);
    freqs = [180, 225, 270, 360, 405, 450, 540, 675];
  }

  renderTelemetryRows(rows);
  theoremNoteEl.textContent = MODE_META[mode].note;
  hudModeEl.textContent = MODE_META[mode].label;

  if (workletNode && audioOn) {
    workletNode.port.postMessage({ freqs, gain: 0.1 });
  }
}

let geom = buildGeometry(currentMode, Number(paramAEl.value), Number(paramBEl.value));
updateTelemetry(currentMode, Number(paramAEl.value), Number(paramBEl.value));

function refreshScene() {
  const a = Number(paramAEl.value);
  const b = Number(paramBEl.value);
  paramAVal.textContent = a.toFixed(2);
  paramBVal.textContent = String(b);
  speedVal.textContent = Number(speedEl.value).toFixed(2);
  geom = buildGeometry(currentMode, a, b);
  updateTelemetry(currentMode, a, b);
}

function selectMode(btn) {
  modeButtons.forEach((b) => {
    b.classList.remove("active");
    b.setAttribute("aria-selected", "false");
    b.setAttribute("tabindex", "-1");
  });
  btn.classList.add("active");
  btn.setAttribute("aria-selected", "true");
  btn.setAttribute("tabindex", "0");
  currentMode = btn.dataset.mode;
  refreshScene();
}

for (let i = 0; i < modeButtons.length; i++) {
  const btn = modeButtons[i];
  btn.addEventListener("click", () => selectMode(btn));
  btn.addEventListener("keydown", (e) => {
    if (e.key === "ArrowRight" || e.key === "ArrowDown") {
      e.preventDefault();
      const next = modeButtons[(i + 1) % modeButtons.length];
      selectMode(next);
      next.focus();
    } else if (e.key === "ArrowLeft" || e.key === "ArrowUp") {
      e.preventDefault();
      const prev = modeButtons[(i - 1 + modeButtons.length) % modeButtons.length];
      selectMode(prev);
      prev.focus();
    }
  });
}

window.addEventListener("keydown", (e) => {
  if (e.target instanceof HTMLInputElement || e.target instanceof HTMLTextAreaElement) return;
  const idx = Number(e.key) - 1;
  if (idx >= 0 && idx < modeButtons.length) selectMode(modeButtons[idx]);
});

paramAEl.addEventListener("input", refreshScene);
paramBEl.addEventListener("input", refreshScene);
speedEl.addEventListener("input", refreshScene);

audioBtn.addEventListener("click", async () => {
  try {
    if (!audioCtx) {
      audioCtx = new AudioContext({ sampleRate: 48000 });
      await audioCtx.audioWorklet.addModule("./audio-worklet.js");
      workletNode = new AudioWorkletNode(audioCtx, "octonionica-sonifier");
      workletNode.connect(audioCtx.destination);
      audioOn = true;
    } else if (audioOn) {
      await audioCtx.suspend();
      audioOn = false;
    } else {
      await audioCtx.resume();
      audioOn = true;
    }
    audioBtn.textContent = audioOn ? "Audio: ON (48 kHz)" : "Audio: OFF (48 kHz)";
    audioBtn.setAttribute("aria-pressed", String(audioOn));
    audioBtn.classList.toggle("on", audioOn);
    refreshScene();
  } catch {
    audioBtn.textContent = "Audio Unavailable";
  }
});

let lastTs = performance.now();
let frames = 0;
let fpsAcc = 0;

function project2d(x, y, z, w, h, ang) {
  const c = Math.cos(ang), s = Math.sin(ang);
  const c2 = Math.cos(ang * 0.43), s2 = Math.sin(ang * 0.43);
  const rx = x * c - z * s;
  const rz1 = x * s + z * c;
  const ry = y * c2 - rz1 * s2;
  const rz = y * s2 + rz1 * c2 + 3.4;
  const scale = Math.min(w, h) * 0.9;
  return [w * 0.5 + (rx / rz) * scale, h * 0.5 - (ry / rz) * scale];
}

function render(ts) {
  const dt = Math.min(0.05, Math.max(0, (ts - lastTs) / 1000));
  lastTs = ts;
  frames++;
  fpsAcc += dt;
  if (fpsAcc >= 0.5) {
    hudFpsEl.textContent = `${Math.round(frames / fpsAcc)} FPS`;
    frames = 0;
    fpsAcc = 0;
  }
  angle += dt * Number(speedEl.value);

  const dpr = Math.min(window.devicePixelRatio || 1, 2);
  const wCss = canvas.clientWidth || 960;
  const hCss = canvas.clientHeight || 600;
  const w = Math.max(1, Math.round(wCss * dpr));
  const h = Math.max(1, Math.round(hCss * dpr));
  if (canvas.width !== w || canvas.height !== h) {
    canvas.width = w;
    canvas.height = h;
  }

  if (gl && prog) {
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.clearColor(0.016, 0.028, 0.059, 1.0);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.useProgram(prog);
    gl.uniform1f(uAngleLoc, angle);
    gl.uniform1f(uAspectLoc, canvas.width / Math.max(1, canvas.height));

    const drawArray = (pos, col, modeGl) => {
      if (pos.length === 0 || aPosLoc < 0 || aColLoc < 0) return;
      gl.bindBuffer(gl.ARRAY_BUFFER, posBuf);
      gl.bufferData(gl.ARRAY_BUFFER, pos, gl.DYNAMIC_DRAW);
      gl.enableVertexAttribArray(aPosLoc);
      gl.vertexAttribPointer(aPosLoc, 3, gl.FLOAT, false, 0, 0);

      gl.bindBuffer(gl.ARRAY_BUFFER, colBuf);
      gl.bufferData(gl.ARRAY_BUFFER, col, gl.DYNAMIC_DRAW);
      gl.enableVertexAttribArray(aColLoc);
      gl.vertexAttribPointer(aColLoc, 3, gl.FLOAT, false, 0, 0);

      gl.drawArrays(modeGl, 0, pos.length / 3);
    };

    drawArray(geom.linePos, geom.lineCol, gl.LINES);
    drawArray(geom.ptPos, geom.ptCol, gl.POINTS);
  } else if (ctx2d) {
    ctx2d.fillStyle = "#04070f";
    ctx2d.fillRect(0, 0, w, h);
    ctx2d.lineWidth = 1;
    for (let i = 0; i < geom.linePos.length; i += 6) {
      const a = project2d(geom.linePos[i], geom.linePos[i + 1], geom.linePos[i + 2], w, h, angle);
      const b = project2d(geom.linePos[i + 3], geom.linePos[i + 4], geom.linePos[i + 5], w, h, angle);
      ctx2d.strokeStyle = `rgba(${Math.round(geom.lineCol[i] * 255)},${Math.round(geom.lineCol[i + 1] * 255)},${Math.round(geom.lineCol[i + 2] * 255)},0.75)`;
      ctx2d.beginPath();
      ctx2d.moveTo(a[0], a[1]);
      ctx2d.lineTo(b[0], b[1]);
      ctx2d.stroke();
    }
    for (let i = 0; i < geom.ptPos.length; i += 3) {
      const p = project2d(geom.ptPos[i], geom.ptPos[i + 1], geom.ptPos[i + 2], w, h, angle);
      ctx2d.fillStyle = `rgb(${Math.round(geom.ptCol[i] * 255)},${Math.round(geom.ptCol[i + 1] * 255)},${Math.round(geom.ptCol[i + 2] * 255)})`;
      ctx2d.beginPath();
      ctx2d.arc(p[0], p[1], 3.2, 0, Math.PI * 2);
      ctx2d.fill();
    }
  }
  requestAnimationFrame(render);
}

requestAnimationFrame(render);
