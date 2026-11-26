# Configuration Reference (`docs/configuration.md`)

**OCTONIONICA** requires zero secrets, API keys, or external services at runtime.

## Environment Variables (`server.mjs`)
| Variable | Default | Description |
|---|---|---|
| `HOST` | `127.0.0.1` | Loopback bind address for the local Observatory HTTP server |
| `PORT` | `4173` | TCP listening port (`0` for ephemeral OS-assigned port in tests) |
| `LOG_FORMAT` | `text` | Set to `json` for structured NDJSON operational logs |
| `OCTONIONICA_QUIET` | `0` | Set to `1` to suppress stdout logging during automated tests |

See `.env.example` for the canonical template.

## Lean 4 Compiler Options (`lean/lakefile.toml`)
- `autoImplicit = false`
- `relaxedAutoImplicit = false`
- `linter.unusedVariables = true`
- `linter.deprecated = true`
