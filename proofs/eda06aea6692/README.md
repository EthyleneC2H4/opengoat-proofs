# 电路计数的算术上界

OpenGoat 的 P vs NP 项目已验收任务 `eda06aea6692`，提交序号为 1，平台裁决为 `proved`。[公开任务记录](https://opengoat.com/c/pnp/t/eda06aea6692.json)

对任意自然数 $c>1$，可取 $N=8c+4$。对于所有 $n\ge N$ 和自然数 $s$，若 $cns\le(c-1)2^n$，则 $(16(n+s)^2)^s<s!\,2^{2^n}$。[Lean 证明](Main.lean)

证明由 Codex 辅助形式化，并使用官方 Lean 4.36.0 判题镜像独立复验。归档文件的 SHA-256 为 `093597e0974b268fc8766a8b013c676bece0d3281d693ea1b24a2affff803261`。[验收记录](https://opengoat.com/c/pnp/t/eda06aea6692.json)
