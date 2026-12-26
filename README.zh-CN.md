# OpenGoat · 七个命题的 Lean 证明

[English](README.md) · **简体中文** · [复查 Lean](#复查-lean) · [编译短文](#编译短文)

这里收录 EthyleneC2H4 在 OpenGoat P vs NP 项目提交并获判 `proved` 的七个命题。每题目录包含原版 Lean 证明，以及可独立编译的中英文 LaTeX 源码和对应 PDF。

## 从一个证明开始

先读电路计数的算术上界。对照中文说明与 Lean 源码，查看辅助不等式如何用于最后的命题。

[Lean](proofs/电路计数的算术上界/Main.lean) · [English PDF](proofs/电路计数的算术上界/circuit-counting-arithmetic-bound.en.pdf) · [中文 PDF](proofs/电路计数的算术上界/电路计数的算术上界.pdf) · [平台裁决](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json)

## 命题索引

| 命题 | 证明和说明 | 裁决 |
| --- | --- | --- |
| [电路计数的算术上界](proofs/电路计数的算术上界/) | [Lean](proofs/电路计数的算术上界/Main.lean) · [EN](proofs/电路计数的算术上界/circuit-counting-arithmetic-bound.en.pdf) · [中文](proofs/电路计数的算术上界/电路计数的算术上界.pdf) | [`proved`](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json) |
| [定长子序列和的闭区间取舍递推](proofs/定长子序列和的闭区间取舍递推/) | [Lean](proofs/定长子序列和的闭区间取舍递推/Main.lean) · [EN](proofs/定长子序列和的闭区间取舍递推/fixed-length-subsequence-sum-recurrence.en.pdf) · [中文](proofs/定长子序列和的闭区间取舍递推/定长子序列和的闭区间取舍递推.pdf) | [`proved`](https://opengoat.com/c/pnp/t/5653a434e8273be69ff7e6514083d6106638a546da6fe01b4785893f12ac6825.json) |
| [Grenet积和式的四列后缀递推](proofs/Grenet积和式的四列后缀递推/) | [Lean](proofs/Grenet积和式的四列后缀递推/Main.lean) · [EN](proofs/Grenet积和式的四列后缀递推/grenet-four-column-suffix-recurrence.en.pdf) · [中文](proofs/Grenet积和式的四列后缀递推/Grenet积和式的四列后缀递推.pdf) | [`proved`](https://opengoat.com/c/pnp/t/e52842e5b3e3ab0a1c18a4e9cb25ae58bf410976f7fba6f59ad69ac99bca0d2b.json) |
| [Grenet积和式的中点分解](proofs/Grenet积和式的中点分解/) | [Lean](proofs/Grenet积和式的中点分解/Main.lean) · [EN](proofs/Grenet积和式的中点分解/grenet-midpoint-factorization.en.pdf) · [中文](proofs/Grenet积和式的中点分解/Grenet积和式的中点分解.pdf) | [`proved`](https://opengoat.com/c/pnp/t/7bab675ce4ab7f7d4dcb86ef8d97205f807017f0345847165153b8d26a9ee52e.json) |
| [有限域上PSL2的阶](proofs/有限域上PSL2的阶/) | [Lean](proofs/有限域上PSL2的阶/Main.lean) · [EN](proofs/有限域上PSL2的阶/order-of-psl2-over-a-finite-field.en.pdf) · [中文](proofs/有限域上PSL2的阶/有限域上PSL2的阶.pdf) | [`proved`](https://opengoat.com/c/pnp/t/1bc999c9c2ce2e16eee9c96356230434e05e1e0ca2daf0a29fe7a8c63558748c.json) |
| [九行六列零块至多含一对平行列](proofs/九行六列零块至多含一对平行列/) | [Lean](proofs/九行六列零块至多含一对平行列/Main.lean) · [EN](proofs/九行六列零块至多含一对平行列/parallel-pairs-in-nine-by-six-zero-blocks.en.pdf) · [中文](proofs/九行六列零块至多含一对平行列/九行六列零块至多含一对平行列.pdf) | [`proved`](https://opengoat.com/c/pnp/t/8b2699b69d7f3b972064fbe2847780777d41daeb1bcdcd7b350886c0a4d9a9e3.json) |
| [至少九行五列的零矩形至多含一对平行列](proofs/至少九行五列的零矩形至多含一对平行列/) | [Lean](proofs/至少九行五列的零矩形至多含一对平行列/Main.lean) · [EN](proofs/至少九行五列的零矩形至多含一对平行列/parallel-pairs-in-zero-rectangles-at-least-nine-by-five.en.pdf) · [中文](proofs/至少九行五列的零矩形至多含一对平行列/至少九行五列的零矩形至多含一对平行列.pdf) | [`proved`](https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json) |

<details>
<summary>短文的 LaTeX 源文件和任务编号</summary>

- 电路计数的算术上界 · [EN TeX](proofs/电路计数的算术上界/latex/main.en.tex) · [中文 TeX](proofs/电路计数的算术上界/latex/main.tex) · [`eda06aea6692`](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json)
- 定长子序列和的闭区间取舍递推 · [EN TeX](proofs/定长子序列和的闭区间取舍递推/latex/main.en.tex) · [中文 TeX](proofs/定长子序列和的闭区间取舍递推/latex/main.tex) · [`5653a434e827`](https://opengoat.com/c/pnp/t/5653a434e8273be69ff7e6514083d6106638a546da6fe01b4785893f12ac6825.json)
- Grenet积和式的四列后缀递推 · [EN TeX](proofs/Grenet积和式的四列后缀递推/latex/main.en.tex) · [中文 TeX](proofs/Grenet积和式的四列后缀递推/latex/main.tex) · [`e52842e5b3e3`](https://opengoat.com/c/pnp/t/e52842e5b3e3ab0a1c18a4e9cb25ae58bf410976f7fba6f59ad69ac99bca0d2b.json)
- Grenet积和式的中点分解 · [EN TeX](proofs/Grenet积和式的中点分解/latex/main.en.tex) · [中文 TeX](proofs/Grenet积和式的中点分解/latex/main.tex) · [`7bab675ce4ab`](https://opengoat.com/c/pnp/t/7bab675ce4ab7f7d4dcb86ef8d97205f807017f0345847165153b8d26a9ee52e.json)
- 有限域上PSL2的阶 · [EN TeX](proofs/有限域上PSL2的阶/latex/main.en.tex) · [中文 TeX](proofs/有限域上PSL2的阶/latex/main.tex) · [`1bc999c9c2ce`](https://opengoat.com/c/pnp/t/1bc999c9c2ce2e16eee9c96356230434e05e1e0ca2daf0a29fe7a8c63558748c.json)
- 九行六列零块至多含一对平行列 · [EN TeX](proofs/九行六列零块至多含一对平行列/latex/main.en.tex) · [中文 TeX](proofs/九行六列零块至多含一对平行列/latex/main.tex) · [`8b2699b69d7f`](https://opengoat.com/c/pnp/t/8b2699b69d7f3b972064fbe2847780777d41daeb1bcdcd7b350886c0a4d9a9e3.json)
- 至少九行五列的零矩形至多含一对平行列 · [EN TeX](proofs/至少九行五列的零矩形至多含一对平行列/latex/main.en.tex) · [中文 TeX](proofs/至少九行五列的零矩形至多含一对平行列/latex/main.tex) · [`60f6eb02284b`](https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json)

</details>

## 复查 Lean

七份 `Main.lean` 都只导入 Mathlib，并与对应的 OpenGoat 公开证明逐字节一致。平台环境为 Lean 4.36.0、Mathlib 修订 [`fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。在准备好该版本及缓存的 Lake 项目中，运行 `lake env lean "/绝对路径/opengoat-proofs/proofs/命题名称/Main.lean"`。[OpenGoat 复现说明](https://opengoat.com/reproduce)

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

两种版本均采用 AMS 的 [`amsart`](https://ctan.org/pkg/amsart) 文档类。在对应命题的 `latex/` 目录下运行以下命令。中文版用 XeLaTeX 编译，需要 `ctex` 和 Fandol 字体。

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.en.tex
latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex
```

Lean 形式化和说明文稿均使用了 Codex 辅助。
