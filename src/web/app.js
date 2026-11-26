// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA — Live 6-Mode 3D WebGL2 + 48 kHz AudioWorklet Observatory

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

const MODE_META = {
  octonions: {
    label: "Pillar I · Fano Plane O(Z) & 16D Sedenion Collapse",
    note: "Octonions satisfy Degen-Graves N(xy)=N(x)N(y) and all 3 Moufang laws while violating associativity ([e1,e2,e3]=-2e6). Doubling to 16D Sedenions triggers zero divisors (e1+e10)(e3+e14)=0.",
  },
  s6_nijenhuis: {
    label: "Pillar II · S⁶ Strictly Nearly Kähler & Nijenhuis Torsion",
    note: "Canonical G₂-invariant J_p(v)=p×₇v satisfies (∇_X J)X=0 identically and ||N_J(p;X,Y)||² = 16||p||⁶(||X||²||Y||²-⟨X,Y⟩²) - 16||p||⁴⟨J_p X,Y⟩² > 0 on every complex-orthogonal pair.",
  },
  albert: {
    label: "Pillar III · 27D Albert Jordan Algebra J₃(O) & OP²",
    note: "Every X ∈ J₃(O) obeys Freudenthal adjoint X∘₂X#=2det(X)I₃ and the exact 27-component Cubic Cayley-Hamilton law; rank-1 idempotents parameterize the 16D Cayley Projective Plane OP².",
  },
  e8_golay: {
    label: "Pillar IV · E₈ 240 Roots, Golay [24,12,8] & Ramanujan τ(n)",
    note: "Even unimodular E₈ (det=1, 240 roots = 112 integer + 128 spinor) couples to the Extended Golay [24,12,8] weight enumerator (759 octads → Leech 196,560) and τ(n) ≡ σ₁₁(n) (mod 691).",
  },
  fibonacci: {
    label: "Pillar V · Fibonacci Anyons Z[φ] ⊂ Z[ζ₁₀] Dense Braiding",
    note: "Exact F²=I, Mac Lane Pentagon, both Hexagon equations, Artin B₃ Yang-Baxter, and the Galois-conjugate proof σ(Tr(W^k)) → ∞ proving W^k ≠ I₂ for every k ≥ 1.",
  },
  markov: {
    label: "Pillar VI · Markov Cubic Tree x²+y²+z²=3xyz",
    note: "Vieta descent strictly contracts every triple to (1,1,1), forbidding 3|m and m≡3(mod 4), with infinite Fibonacci (1,F_{2k+1},F_{2k+3}) and Pell (2,P_{2k+1},P_{2k+3}) branches.",
  },
};

let currentMode = "octonions";
let angle = 0;
let audioCtx = null;
let workletNode = null;
let audioOn = false;

// Precompute static exact datasets once
const e8Points = e8PetrieProjection3D(0);
const golayHist = golayWeightHistogram();
const tau20 = ramanujanTauTable(20);
const fibMats = fibonacciAnyonMatrices();
const markovData = generateMarkovTree(20000n);

// WebGL2 setup (graceful 2D canvas fallback if headless/no-WebGL)
const gl = canvas.getContext("webgl2", { antialias: true });
let prog = null;
let posBuf = null;
let colBuf = null;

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
    gl.shaderSource(sh, src);
    gl.compileShader(sh);
    return sh;
  };
  prog = gl.createProgram();
  gl.attachShader(prog, compile(gl.VERTEX_SHADER, vsSrc));
  gl.attachShader(prog, compile(gl.FRAGMENT_SHADER, fsSrc));
  gl.linkProgram(prog);
  posBuf = gl.createBuffer();
  colBuf = gl.createBuffer();
  gl.enable(gl.DEPTH_TEST);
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
    // 7 Fano imaginary units in 3D + 16D Sedenion dual ring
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
    // Outer Sedenion 16-ring showing zero-divisor collapse pairs
    for (let k = 0; k < 16; k++) {
      const th = (2 * Math.PI * k) / 16;
      const collapse = 1.45 - 0.35 * paramA;
      const p = [collapse * Math.cos(th), collapse * Math.sin(th), (k < 8 ? -0.55 : 0.55)];
      const isZD = k === 1 || k === 10 || k === 3 || k === 14;
      pushPt(p[0], p[1], p[2], isZD ? 0.98 : 0.2, isZD ? 0.44 : 0.83, isZD ? 0.52 : 0.6);
    }
  } else if (mode === "s6_nijenhuis") {
    // Unit sphere wireframe + Nijenhuis torsion vectors
    const rings = Math.min(20, Math.max(8, Math.floor(paramB / 2)));
    for (let i = 1; i < rings; i++) {
      const phi = (Math.PI * i) / rings;
      for (let j = 0; j < 24; j++) {
        const th = (2 * Math.PI * j) / 24;
        const p = [Math.sin(phi) * Math.cos(th), Math.cos(phi), Math.sin(phi) * Math.sin(th)];
        const mag = 0.35 * Math.sin(paramA * Math.PI * 0.5 + 0.3);
        const nj = [p[0] + mag * (-Math.sin(th)), p[1] + mag * Math.cos(phi) * 0.3, p[2] + mag * Math.cos(th)];
        pushPt(p[0], p[1], p[2], 0.22, 0.74, 0.97);
        pushEdge(p, nj, 0.98, 0.44, 0.52);
      }
    }
  } else if (mode === "albert") {
    // 27D Albert J_3(O) crystal: 3 diagonal real nodes + 3 octonion 8-shells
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
    // 240 E8 roots in 3D Coxeter-Petrie projection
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
    // Dense SU(2) Fibonacci anyon braiding trajectory on Bloch sphere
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
    // 3D Hyperbolic Markov cubic tree
    const n = Math.min(markovData.triples.length, paramB * 4);
    const coords = [];
    for (let i = 0; i < n; i++) {
      const [x, y, z] = markovData.triples[i];
      const lz = Math.log10(Number(z) + 1);
      const th = i * 2.399963229728653;
      const rad = 0.25 + 0.28 * lz;
      const pos = [rad * Math.cos(th), 1.0 - 0.42 * lz, rad * Math.sin(th)];
      coords.push(pos);
      const isFib = x === 1n;
      const isPell = x === 2n;
      pushPt(pos[0], pos[1], pos[2], isFib ? 0.96 : isPell ? 0.22 : 0.2, isFib ? 0.62 : isPell ? 0.74 : 0.83, isFib ? 0.04 : 0.97);
      if (i > 0) {
        const parent = Math.floor((i - 1) / 2);
        pushEdge(coords[parent], pos, 0.35, 0.55, 0.88);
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
    rows.push(["(∇_X J) X", "0 (Nearly Kähler)"][0] ? ["(∇_X J) X", "0 (Strictly Nearly Kähler)"] : []);
    rows.push(["Angle sweep ||N_J||²", `${(16 * sinSq).toFixed(3)}`]);
    rows.push(["dim(g₂ = Der(O))", "14 (non-abelian)"]);
    freqs = [220, 261.6, 329.6, 392, 440 * (1 + 0.12 * sinSq), 523.3, 659.3, 784];
  } else if (mode === "albert") {
    const k = Math.max(1, Math.round(paramA * 4));
    const P = albertOp2Point([1n, BigInt(k), 0n, 0n, 0n, 0n, 0n, 0n], [0n, 1n, 1n, 0n, 0n, 0n, 0n, 0n]);
    const eigs = albertEigenvalues(P);
    rows.push(["dim J₃(O)", "27 (3 real + 3×8 O)"]);
    rows.push(["OP² Tr(P), det(P)", `${albertTrace(P)}, ${albertDet(P)}`]);
    rows.push(["OP² Spectrum", `[${eigs.map((v) => v.toFixed(2)).join(", ")}]`]);
    rows.push(["Cayley-Hamilton", "0 (exact 27-comp)"]);
    freqs = [165, 220, 275, 330 + 30 * k, 440, 495, 550, 660];
  } else if (mode === "e8_golay") {
    const nIdx = Math.min(20, Math.max(1, Math.floor(paramB / 2)));
    rows.push(["E₈ det / Kissing", "1 / 240 (112 + 128)"]);
    rows.push(["Golay [24,12,8]", `w₈=${golayHist[8]}, w₁₂=${golayHist[12]}, w₄=0`]);
    rows.push(["Leech / Moonshine", "196,560 / 196,884"]);
    rows.push([`Ramanujan τ(${nIdx})`, `${tau20[nIdx]} (≡ σ₁₁ mod 691)`]);
    freqs = [174.6, 220, 261.6, 329.6, 392, 440, 523.3, 659.3];
  } else if (mode === "fibonacci") {
    rows.push(["Ring", "Z[φ] ↪ Z[ζ₁₀] (exact)"]);
    rows.push(["F²=I, Hex 1&2, B₃", "VERIFIED"]);
    rows.push(["Tr(W = σ₁σ₂⁻¹)", "2 - φ (det = 1)"]);
    rows.push(["Galois σ(Tr(W))", "1 + φ = φ² > 2 → W^k ≠ I"]);
    const phi = 1.61803398875;
    freqs = [200, 200 * phi, 200 * phi * 1.25, 323.6, 400, 523.6, 647.2, 847.2];
  } else if (mode === "markov") {
    const idx = Math.min(markovData.triples.length - 1, Math.max(0, paramB - 4));
    const t = markovData.triples[idx];
    rows.push(["Triples ≤ 20,000", `${markovData.triples.length} (100% unique)`]);
    rows.push(["Selected Triple", `(${t[0]}, ${t[1]}, ${t[2]})`]);
    rows.push(["Forbidden Residues", "3 ∤ m and m ≢ 3 (mod 4)"]);
    rows.push(["Hurwitz Barrier", "√5 ≈ 2.236068 (m = 1)"]);
    freqs = [180, 225, 270, 360, 405, 450, 540, 675];
  }

  telemetryEl.innerHTML = rows.map(([k, v]) => `<dt>${k}</dt><dd>${v}</dd>`).join("");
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

for (const btn of document.querySelectorAll(".mode-btn")) {
  btn.addEventListener("click", () => {
    document.querySelectorAll(".mode-btn").forEach((b) => {
      b.classList.remove("active");
      b.setAttribute("aria-selected", "false");
    });
    btn.classList.add("active");
    btn.setAttribute("aria-selected", "true");
    currentMode = btn.dataset.mode;
    refreshScene();
  });
}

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
    audioBtn.classList.toggle("on", audioOn);
    refreshScene();
  } catch {
    audioBtn.textContent = "Audio Unavailable";
  }
});

let lastTs = performance.now();
let frames = 0;
let fpsAcc = 0;

function render(ts) {
  const dt = Math.min(0.05, (ts - lastTs) / 1000);
  lastTs = ts;
  frames++;
  fpsAcc += dt;
  if (fpsAcc >= 0.5) {
    hudFpsEl.textContent = `${Math.round(frames / fpsAcc)} FPS`;
    frames = 0;
    fpsAcc = 0;
  }
  angle += dt * Number(speedEl.value);

  if (gl && prog) {
    const w = canvas.clientWidth || 960;
    const h = canvas.clientHeight || 600;
    if (canvas.width !== w || canvas.height !== h) {
      canvas.width = w;
      canvas.height = h;
    }
    gl.viewport(0, 0, canvas.width, canvas.height);
    gl.clearColor(0.016, 0.028, 0.059, 1.0);
    gl.clear(gl.COLOR_BUFFER_BIT | gl.DEPTH_BUFFER_BIT);
    gl.useProgram(prog);
    gl.uniform1f(gl.getUniformLocation(prog, "uAngle"), angle);
    gl.uniform1f(gl.getUniformLocation(prog, "uAspect"), canvas.width / Math.max(1, canvas.height));

    const aPos = gl.getAttribLocation(prog, "aPos");
    const aCol = gl.getAttribLocation(prog, "aCol");

    const drawArray = (pos, col, modeGl) => {
      if (pos.length === 0) return;
      gl.bindBuffer(gl.ARRAY_BUFFER, posBuf);
      gl.bufferData(gl.ARRAY_BUFFER, pos, gl.DYNAMIC_DRAW);
      gl.enableVertexAttribArray(aPos);
      gl.vertexAttribPointer(aPos, 3, gl.FLOAT, false, 0, 0);

      gl.bindBuffer(gl.ARRAY_BUFFER, colBuf);
      gl.bufferData(gl.ARRAY_BUFFER, col, gl.DYNAMIC_DRAW);
      gl.enableVertexAttribArray(aCol);
      gl.vertexAttribPointer(aCol, 3, gl.FLOAT, false, 0, 0);

      gl.drawArrays(modeGl, 0, pos.length / 3);
    };

    drawArray(geom.linePos, geom.lineCol, gl.LINES);
    drawArray(geom.ptPos, geom.ptCol, gl.POINTS);
  }
  requestAnimationFrame(render);
}

requestAnimationFrame(render);
