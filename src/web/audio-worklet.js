// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA 48 kHz Polyphonic Invariant Sonifier AudioWorklet

class OctonionicaSonifier extends AudioWorkletProcessor {
  constructor() {
    super();
    this.phases = new Float64Array(8);
    this.freqs = new Float64Array([220, 275, 330, 440, 550, 660, 770, 880]);
    this.targetFreqs = new Float64Array([220, 275, 330, 440, 550, 660, 770, 880]);
    this.gain = 0.08;
    this.targetGain = 0.08;
    this.port.onmessage = (e) => {
      if (e.data && Array.isArray(e.data.freqs)) {
        for (let i = 0; i < 8; i++) {
          this.targetFreqs[i] = Math.max(55, Math.min(2400, Number(e.data.freqs[i]) || 220));
        }
      }
      if (e.data && typeof e.data.gain === "number") {
        this.targetGain = Math.max(0, Math.min(0.25, e.data.gain));
      }
    };
  }

  process(_inputs, outputs) {
    const out = outputs[0];
    if (!out || out.length === 0) return true;
    const ch0 = out[0];
    const ch1 = out[1] || ch0;
    const invSr = 1 / sampleRate;
    const twoPi = 2 * Math.PI;
    const slew = 0.0025;
    for (let i = 0; i < ch0.length; i++) {
      this.gain += (this.targetGain - this.gain) * slew;
      let l = 0;
      let r = 0;
      for (let v = 0; v < 8; v++) {
        this.freqs[v] += (this.targetFreqs[v] - this.freqs[v]) * slew;
        this.phases[v] += twoPi * this.freqs[v] * invSr;
        if (this.phases[v] > twoPi) this.phases[v] -= twoPi;
        const s = Math.sin(this.phases[v]) * (1 / (1 + 0.18 * v));
        const pan = (v / 7);
        l += s * (1 - pan * 0.5);
        r += s * (0.5 + pan * 0.5);
      }
      ch0[i] = l * this.gain * 0.18;
      if (ch1 !== ch0) ch1[i] = r * this.gain * 0.18;
    }
    return true;
  }
}

registerProcessor("octonionica-sonifier", OctonionicaSonifier);
