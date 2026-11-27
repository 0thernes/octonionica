// SPDX-License-Identifier: Apache-2.0
// Copyright (c) 2026 Alexander Stephen Donahue
// OCTONIONICA Hardened HTTP Server Contract, Traversal Jail & Failure-Injection Tests

import assert from "node:assert/strict";
import fs from "node:fs";
import http from "node:http";
import os from "node:os";
import path from "node:path";
import { createObservatoryServer, resolveSafeFile } from "../server.mjs";

function request(port, reqPath, method = "GET") {
  return new Promise((resolve, reject) => {
    const req = http.request({ host: "127.0.0.1", port, path: reqPath, method }, (res) => {
      let body = "";
      res.setEncoding("utf8");
      res.on("data", (c) => (body += c));
      res.on("end", () => resolve({ status: res.statusCode, headers: res.headers, body }));
    });
    req.on("error", reject);
    req.end();
  });
}

process.env.OCTONIONICA_QUIET = "1";

const server = createObservatoryServer();
await new Promise((r) => server.listen(0, "127.0.0.1", r));
const { port } = server.address();

let passed = 0;
try {
  // 1. /healthz JSON contract + security headers
  const h = await request(port, "/healthz");
  assert.equal(h.status, 200);
  const hj = JSON.parse(h.body);
  assert.equal(hj.status, "ok");
  assert.equal(hj.pillars, 6);
  assert.equal(h.headers["x-content-type-options"], "nosniff");
  assert.equal(h.headers["x-frame-options"], "DENY");
  assert.ok(h.headers["content-security-policy"].includes("default-src 'self'"));
  assert.ok(h.headers["content-security-policy"].includes("style-src 'self'"));
  assert.ok(!h.headers["content-security-policy"].includes("unsafe-inline"));
  passed++;

  // 2. Root index.html serves 200 HTML
  const root = await request(port, "/");
  assert.equal(root.status, 200);
  assert.ok(root.headers["content-type"].includes("text/html"));
  assert.ok(root.body.includes("OCTONIONICA"));
  passed++;

  // 3. Engine ES module serves 200 JS
  const eng = await request(port, "/engine/octonionica-core.js");
  assert.equal(eng.status, 200);
  assert.ok(eng.headers["content-type"].includes("text/javascript"));
  passed++;

  // 4. Directory traversal blocked (403)
  const trav = await request(port, "/%2e%2e/package.json");
  assert.equal(trav.status, 403);
  passed++;

  // 5. Malformed URI encoding blocked (400)
  const bad = await request(port, "/%E0%A4%A");
  assert.equal(bad.status, 400);
  passed++;

  // 6. Non-GET/HEAD method rejected (405)
  const post = await request(port, "/healthz", "POST");
  assert.equal(post.status, 405);
  passed++;
} finally {
  await new Promise((r) => server.close(r));
}

// 7. Fault-injection test: simulated disk EIO returns clean 500 without crashing server
const eioServer = createObservatoryServer({
  readFileFn(_fp, cb) {
    const err = new Error("Simulated disk I/O failure");
    err.code = "EIO";
    cb(err);
  },
});
await new Promise((r) => eioServer.listen(0, "127.0.0.1", r));
const eioPort = eioServer.address().port;
try {
  const r500 = await request(eioPort, "/");
  assert.equal(r500.status, 500);
  const alive = await request(eioPort, "/healthz");
  assert.equal(alive.status, 200);
  passed++;
} finally {
  await new Promise((r) => eioServer.close(r));
}

// 8. Symlink / junction escape jail test: symlink pointing outside root MUST return 403
const tmpBase = fs.mkdtempSync(path.join(os.tmpdir(), "octonionica-jail-"));
const jailDir = path.join(tmpBase, "root");
const outsideDir = path.join(tmpBase, "outside");
fs.mkdirSync(jailDir);
fs.mkdirSync(outsideDir);
const secretFile = path.join(outsideDir, "secret.txt");
fs.writeFileSync(secretFile, "outside-secret", "utf8");
const escapeLink = path.join(jailDir, "escape-dir");
try {
  fs.symlinkSync(outsideDir, escapeLink, process.platform === "win32" ? "junction" : "dir");
  const resEscape = resolveSafeFile([["", jailDir]], "/escape-dir/secret.txt");
  assert.equal(resEscape.status, 403);
  passed++;
} finally {
  fs.rmSync(tmpBase, { recursive: true, force: true });
}

console.log(`ALL ${passed}/8 server security, symlink-jail & fault-injection tests PASSED.`);
