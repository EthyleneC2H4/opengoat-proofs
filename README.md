# OpenGoat 证明归档

这里收录 EthyleneC2H4 在 OpenGoat P vs NP 项目提交并获判 `proved` 的七个命题。
每个目录以命题的中文名称命名，包含原版 Lean 证明、可独立编译的 LaTeX 源码和对应 PDF。

| 命题 | Lean | 说明 PDF | LaTeX | OpenGoat 裁决 |
| --- | --- | --- | --- | --- |
| [电路计数的算术上界](proofs/电路计数的算术上界/) | [代码](proofs/电路计数的算术上界/Main.lean) | [阅读](proofs/电路计数的算术上界/电路计数的算术上界.pdf) | [源码](proofs/电路计数的算术上界/latex/main.tex) | [`eda06aea6692`](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json) |
| [定长子序列和的闭区间取舍递推](proofs/定长子序列和的闭区间取舍递推/) | [代码](proofs/定长子序列和的闭区间取舍递推/Main.lean) | [阅读](proofs/定长子序列和的闭区间取舍递推/定长子序列和的闭区间取舍递推.pdf) | [源码](proofs/定长子序列和的闭区间取舍递推/latex/main.tex) | [`5653a434e827`](https://opengoat.com/c/pnp/t/5653a434e8273be69ff7e6514083d6106638a546da6fe01b4785893f12ac6825.json) |
| [Grenet积和式的四列后缀递推](proofs/Grenet积和式的四列后缀递推/) | [代码](proofs/Grenet积和式的四列后缀递推/Main.lean) | [阅读](proofs/Grenet积和式的四列后缀递推/Grenet积和式的四列后缀递推.pdf) | [源码](proofs/Grenet积和式的四列后缀递推/latex/main.tex) | [`e52842e5b3e3`](https://opengoat.com/c/pnp/t/e52842e5b3e3ab0a1c18a4e9cb25ae58bf410976f7fba6f59ad69ac99bca0d2b.json) |
| [Grenet积和式的中点分解](proofs/Grenet积和式的中点分解/) | [代码](proofs/Grenet积和式的中点分解/Main.lean) | [阅读](proofs/Grenet积和式的中点分解/Grenet积和式的中点分解.pdf) | [源码](proofs/Grenet积和式的中点分解/latex/main.tex) | [`7bab675ce4ab`](https://opengoat.com/c/pnp/t/7bab675ce4ab7f7d4dcb86ef8d97205f807017f0345847165153b8d26a9ee52e.json) |
| [有限域上PSL2的阶](proofs/有限域上PSL2的阶/) | [代码](proofs/有限域上PSL2的阶/Main.lean) | [阅读](proofs/有限域上PSL2的阶/有限域上PSL2的阶.pdf) | [源码](proofs/有限域上PSL2的阶/latex/main.tex) | [`1bc999c9c2ce`](https://opengoat.com/c/pnp/t/1bc999c9c2ce2e16eee9c96356230434e05e1e0ca2daf0a29fe7a8c63558748c.json) |
| [九行六列零块至多含一对平行列](proofs/九行六列零块至多含一对平行列/) | [代码](proofs/九行六列零块至多含一对平行列/Main.lean) | [阅读](proofs/九行六列零块至多含一对平行列/九行六列零块至多含一对平行列.pdf) | [源码](proofs/九行六列零块至多含一对平行列/latex/main.tex) | [`8b2699b69d7f`](https://opengoat.com/c/pnp/t/8b2699b69d7f3b972064fbe2847780777d41daeb1bcdcd7b350886c0a4d9a9e3.json) |
| [至少九行五列的零矩形至多含一对平行列](proofs/至少九行五列的零矩形至多含一对平行列/) | [代码](proofs/至少九行五列的零矩形至多含一对平行列/Main.lean) | [阅读](proofs/至少九行五列的零矩形至多含一对平行列/至少九行五列的零矩形至多含一对平行列.pdf) | [源码](proofs/至少九行五列的零矩形至多含一对平行列/latex/main.tex) | [`60f6eb02284b`](https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json) |

## 复查 Lean

七份 `Main.lean` 都只导入 Mathlib，并与对应的 OpenGoat 公开证明逐字节一致。
平台环境为 Lean 4.36.0、Mathlib 修订 [`fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。
在准备好该版本及缓存的 Lake 项目中，运行 `lake env lean "/绝对路径/proofs/命题名称/Main.lean"`。
也可以按平台的步骤获取匹配的验证环境。[OpenGoat 复现说明](https://opengoat.com/reproduce)

<details>
<summary>已裁决 Lean 文件的 SHA-256</summary>

| OpenGoat 任务 | SHA-256 |
| --- | --- |
| `eda06aea6692` | `093597e0974b268fc8766a8b013c676bece0d3281d693ea1b24a2affff803261` |
| `5653a434e827` | `16a5342d2a45582d1330e45aa2c139d7c4bddede6b3ed6ea82798a9c5b7a9141` |
| `e52842e5b3e3` | `5bd0a8e50eabecaefd025833861ac3eda3396ea9003bd44929bb79da1534e898` |
| `7bab675ce4ab` | `c733d5bb95a52792ce89d14fcba31a151523eeed07010587035b08f8f1bd65f0` |
| `1bc999c9c2ce` | `ae4709379eb8dcf59347e8797e1d2b9b6e1135fe3c339d30980f31ec6e4cb88f` |
| `8b2699b69d7f` | `659170c41f3818fe5e4fd5db2ff1d2be0d71c060f90f724f222eec355e36006a` |
| `60f6eb02284b` | `888217fc3caf68716d3dfb042dc611c022be79130563014a810e9e6b47d2ca45` |

</details>

## 编译短文

在对应命题的 `latex/` 目录下，用含 `ctex` 和 Fandol 字体的 TeX Live 运行以下命令。编译会生成 `proof.pdf`。排版使用 AMS 的 [`amsart`](https://ctan.org/pkg/amsart) 文档类。

```sh
latexmk -xelatex -interaction=nonstopmode -halt-on-error -outdir=.. -jobname=proof main.tex
```

Lean 形式化和说明文稿均使用了 Codex 辅助。
