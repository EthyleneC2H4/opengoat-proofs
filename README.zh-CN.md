# OpenGoat 证明归档

[English](README.md) · **简体中文** · [研究进展](progress/README.zh-CN.md) · [复验](#复查-lean)

这里归档 EthyleneC2H4 在 OpenGoat P vs NP 项目获判 `proved` 的 29 份 Lean 证明。每题配有中英文证明说明、LaTeX 源码及平台裁决链接。

[研究进展](progress/README.zh-CN.md)收录 50 组材料，包括本地证明、部分结果、已采纳的分解、被拒稿件及有限计算记录。

2026 年 12 月 31 日（北京时间）复核了 71 张相关公开题卡，并对照了 12 月 29 日生成的公开证明目录。OpenGoat 的认证交卷查询返回 `switched-off`。[同步记录](archive.json)

## 从一份证明开始

可以将电路计数算术上界的 Lean 文件与新版说明对读，查看每个辅助不等式如何进入最终陈述。

[Lean](proofs/电路计数的算术上界/Main.lean) · [EN PDF](proofs/电路计数的算术上界/circuit-counting-arithmetic-bound.en.pdf) · [中文 PDF](proofs/电路计数的算术上界/电路计数的算术上界.pdf) · [EN TeX](proofs/电路计数的算术上界/latex/main.en.tex) · [中文 TeX](proofs/电路计数的算术上界/latex/main.tex) · [OpenGoat](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json)

## 命题索引

| 命题 | 证明与说明 | 裁决 |
| --- | --- | --- |
| [电路计数的算术上界](proofs/电路计数的算术上界/) | [Lean](proofs/电路计数的算术上界/Main.lean) · [EN PDF](proofs/电路计数的算术上界/circuit-counting-arithmetic-bound.en.pdf) · [中文 PDF](proofs/电路计数的算术上界/电路计数的算术上界.pdf) | [`proved`](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json) |
| [定长子序列和的闭区间取舍递推](proofs/定长子序列和的闭区间取舍递推/) | [Lean](proofs/定长子序列和的闭区间取舍递推/Main.lean) · [EN PDF](proofs/定长子序列和的闭区间取舍递推/fixed-length-subsequence-sum-recurrence.en.pdf) · [中文 PDF](proofs/定长子序列和的闭区间取舍递推/定长子序列和的闭区间取舍递推.pdf) | [`proved`](https://opengoat.com/c/pnp/t/5653a434e8273be69ff7e6514083d6106638a546da6fe01b4785893f12ac6825.json) |
| [Grenet积和式的四列后缀递推](proofs/Grenet积和式的四列后缀递推/) | [Lean](proofs/Grenet积和式的四列后缀递推/Main.lean) · [EN PDF](proofs/Grenet积和式的四列后缀递推/grenet-four-column-suffix-recurrence.en.pdf) · [中文 PDF](proofs/Grenet积和式的四列后缀递推/Grenet积和式的四列后缀递推.pdf) | [`proved`](https://opengoat.com/c/pnp/t/e52842e5b3e3ab0a1c18a4e9cb25ae58bf410976f7fba6f59ad69ac99bca0d2b.json) |
| [Grenet积和式的中点分解](proofs/Grenet积和式的中点分解/) | [Lean](proofs/Grenet积和式的中点分解/Main.lean) · [EN PDF](proofs/Grenet积和式的中点分解/grenet-midpoint-factorization.en.pdf) · [中文 PDF](proofs/Grenet积和式的中点分解/Grenet积和式的中点分解.pdf) | [`proved`](https://opengoat.com/c/pnp/t/7bab675ce4ab7f7d4dcb86ef8d97205f807017f0345847165153b8d26a9ee52e.json) |
| [有限域上PSL2的阶](proofs/有限域上PSL2的阶/) | [Lean](proofs/有限域上PSL2的阶/Main.lean) · [EN PDF](proofs/有限域上PSL2的阶/order-of-psl2-over-a-finite-field.en.pdf) · [中文 PDF](proofs/有限域上PSL2的阶/有限域上PSL2的阶.pdf) | [`proved`](https://opengoat.com/c/pnp/t/1bc999c9c2ce2e16eee9c96356230434e05e1e0ca2daf0a29fe7a8c63558748c.json) |
| [九行六列零块至多含一对平行列](proofs/九行六列零块至多含一对平行列/) | [Lean](proofs/九行六列零块至多含一对平行列/Main.lean) · [EN PDF](proofs/九行六列零块至多含一对平行列/parallel-pairs-in-nine-by-six-zero-blocks.en.pdf) · [中文 PDF](proofs/九行六列零块至多含一对平行列/九行六列零块至多含一对平行列.pdf) | [`proved`](https://opengoat.com/c/pnp/t/8b2699b69d7f3b972064fbe2847780777d41daeb1bcdcd7b350886c0a4d9a9e3.json) |
| [至少九行五列的零矩形至多含一对平行列](proofs/至少九行五列的零矩形至多含一对平行列/) | [Lean](proofs/至少九行五列的零矩形至多含一对平行列/Main.lean) · [EN PDF](proofs/至少九行五列的零矩形至多含一对平行列/parallel-pairs-in-zero-rectangles-at-least-nine-by-five.en.pdf) · [中文 PDF](proofs/至少九行五列的零矩形至多含一对平行列/至少九行五列的零矩形至多含一对平行列.pdf) | [`proved`](https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json) |
| [矩形叶的有符号和与预测错误](proofs/矩形叶的有符号和与预测错误/) | [Lean](proofs/矩形叶的有符号和与预测错误/Main.lean) · [EN PDF](proofs/矩形叶的有符号和与预测错误/proof.en.pdf) · [中文 PDF](proofs/矩形叶的有符号和与预测错误/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/f9b4b9b62ea44970b931f96ab102024c7efcd5997f3bf9712a123978efdf6c03.json) |
| [加权坐标乘积中提取非零项](proofs/加权坐标乘积中提取非零项/) | [Lean](proofs/加权坐标乘积中提取非零项/Main.lean) · [EN PDF](proofs/加权坐标乘积中提取非零项/proof.en.pdf) · [中文 PDF](proofs/加权坐标乘积中提取非零项/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/4227af390a80c0f49892919dee907c8dac44f0774922dd848156e7870ca2bbda.json) |
| [非负权重乘积界的张量化](proofs/非负权重乘积界的张量化/) | [Lean](proofs/非负权重乘积界的张量化/Main.lean) · [EN PDF](proofs/非负权重乘积界的张量化/proof.en.pdf) · [中文 PDF](proofs/非负权重乘积界的张量化/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/fa62c508bfe2524dec95d412a9b6e7d85f961642811e9780ab557de08592b558.json) |
| [有限几何矩阵的能量与距离下界](proofs/有限几何矩阵的能量与距离下界/) | [Lean](proofs/有限几何矩阵的能量与距离下界/Main.lean) · [EN PDF](proofs/有限几何矩阵的能量与距离下界/proof.en.pdf) · [中文 PDF](proofs/有限几何矩阵的能量与距离下界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/e1a74703ba428b8c22381de2b200f55955c06d4d4c128214ad92d9055090ead8.json) |
| [缓存列表编码的长度下界](proofs/缓存列表编码的长度下界/) | [Lean](proofs/缓存列表编码的长度下界/Main.lean) · [EN PDF](proofs/缓存列表编码的长度下界/proof.en.pdf) · [中文 PDF](proofs/缓存列表编码的长度下界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/fe37fe56732e4ea6fd0214bdd478398a891926098262dc2e5ecfc803831a630a.json) |
| [按函数像去重保持可达值](proofs/按函数像去重保持可达值/) | [Lean](proofs/按函数像去重保持可达值/Main.lean) · [EN PDF](proofs/按函数像去重保持可达值/proof.en.pdf) · [中文 PDF](proofs/按函数像去重保持可达值/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/43a0a28e2511c195ed4455cca66cfa6fdd1e2d54c59b4453956c18312f24ad02.json) |
| [两个整数行列式的乘积恒等式](proofs/两个整数行列式的乘积恒等式/) | [Lean](proofs/两个整数行列式的乘积恒等式/Main.lean) · [EN PDF](proofs/两个整数行列式的乘积恒等式/proof.en.pdf) · [中文 PDF](proofs/两个整数行列式的乘积恒等式/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/e153bac01f6c168f3b4351ade8ae65789cb982904bba2f244b4c92084c40942f.json) |
| [两类例外的位置必相同](proofs/两类例外的位置必相同/) | [Lean](proofs/两类例外的位置必相同/Main.lean) · [EN PDF](proofs/两类例外的位置必相同/proof.en.pdf) · [中文 PDF](proofs/两类例外的位置必相同/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/ed119105c00b45052dd1a7dcd89679a1dc69e4ab9f6252c0f36542b56b1b1fc2.json) |
| [五阶仿射平面全零矩形的行列数界](proofs/五阶仿射平面全零矩形的行列数界/) | [Lean](proofs/五阶仿射平面全零矩形的行列数界/Main.lean) · [EN PDF](proofs/五阶仿射平面全零矩形的行列数界/proof.en.pdf) · [中文 PDF](proofs/五阶仿射平面全零矩形的行列数界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/ee79e8ff0f5a83e4efa17b46734150c83af8517e1cb6c7d61fccfde70fb9dfe2.json) |
| [指定列下全零矩形的剩余面积](proofs/指定列下全零矩形的剩余面积/) | [Lean](proofs/指定列下全零矩形的剩余面积/Main.lean) · [EN PDF](proofs/指定列下全零矩形的剩余面积/proof.en.pdf) · [中文 PDF](proofs/指定列下全零矩形的剩余面积/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/c5c8505bfd8410db878619949835ff4df47725ed879cc949e354676334517070.json) |
| [第22列的剩余面积上界](proofs/第22列的剩余面积上界/) | [Lean](proofs/第22列的剩余面积上界/Main.lean) · [EN PDF](proofs/第22列的剩余面积上界/proof.en.pdf) · [中文 PDF](proofs/第22列的剩余面积上界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/b14524cda0e840da77b8613a7972d3fa6a5b75fc1c2bde7b1f097b02a1e6b646.json) |
| [封闭行集的加权计数上界](proofs/封闭行集的加权计数上界/) | [Lean](proofs/封闭行集的加权计数上界/Main.lean) · [EN PDF](proofs/封闭行集的加权计数上界/proof.en.pdf) · [中文 PDF](proofs/封闭行集的加权计数上界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/5b163333feddacada829b57f3395ce1354abe80746474ccaaf1921a7cb471f22.json) |
| [十行五列全零矩形的31个代表](proofs/十行五列全零矩形的31个代表/) | [Lean](proofs/十行五列全零矩形的31个代表/Main.lean) · [EN PDF](proofs/十行五列全零矩形的31个代表/proof.en.pdf) · [中文 PDF](proofs/十行五列全零矩形的31个代表/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/f720cae381f0192d86891336fb36a205e11aa40ab27a7ccabdcfed3ab7784889.json) |
| [二元滑动路径的转弯上界](proofs/二元滑动路径的转弯上界/) | [Lean](proofs/二元滑动路径的转弯上界/Main.lean) · [EN PDF](proofs/二元滑动路径的转弯上界/proof.en.pdf) · [中文 PDF](proofs/二元滑动路径的转弯上界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/0dab92e9694ca810a20e0031b6913fbd10429d716cb28ef05ce7191fef52639c.json) |
| [数独中省略的行列宫检查可恢复](proofs/数独中省略的行列宫检查可恢复/) | [Lean](proofs/数独中省略的行列宫检查可恢复/Main.lean) · [EN PDF](proofs/数独中省略的行列宫检查可恢复/proof.en.pdf) · [中文 PDF](proofs/数独中省略的行列宫检查可恢复/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/90a68c8441bfdc769af7c2d2d2ed45dabf55a9f8d2076105110ce0dfc599f5c5.json) |
| [鸽巢原理的Nullstellensatz系数次数下界](proofs/鸽巢原理的Nullstellensatz系数次数下界/) | [Lean](proofs/鸽巢原理的Nullstellensatz系数次数下界/Main.lean) · [EN PDF](proofs/鸽巢原理的Nullstellensatz系数次数下界/proof.en.pdf) · [中文 PDF](proofs/鸽巢原理的Nullstellensatz系数次数下界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/3412dc6f794fe43e5971384361b84a2df3995e9bb9e809913e08d99d1caa71b0.json) |
| [23点七元块设计的二元关联矩阵秩](proofs/23点七元块设计的二元关联矩阵秩/) | [Lean](proofs/23点七元块设计的二元关联矩阵秩/Main.lean) · [EN PDF](proofs/23点七元块设计的二元关联矩阵秩/proof.en.pdf) · [中文 PDF](proofs/23点七元块设计的二元关联矩阵秩/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/48ea36bf2d0a43a42b9e6638824bdfbe4caeb3856a8dc7cd120b4cea96d2796f.json) |
| [四阶积和式指定零点处的Hessian非退化](proofs/四阶积和式指定零点处的Hessian非退化/) | [Lean](proofs/四阶积和式指定零点处的Hessian非退化/Main.lean) · [EN PDF](proofs/四阶积和式指定零点处的Hessian非退化/proof.en.pdf) · [中文 PDF](proofs/四阶积和式指定零点处的Hessian非退化/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/da5c3aab8bebf3c1eda20363c1768ac5dcc011387c8bef2a467f7deffc09e82e.json) |
| [有限域球面覆盖的次数下界](proofs/有限域球面覆盖的次数下界/) | [Lean](proofs/有限域球面覆盖的次数下界/Main.lean) · [EN PDF](proofs/有限域球面覆盖的次数下界/proof.en.pdf) · [中文 PDF](proofs/有限域球面覆盖的次数下界/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/be3a15bac36b9b3b62b69d53e4402c8afee487924849342f44609f2d080c248d.json) |
| [二阶三矩阵迹的Strassen七项分解](proofs/二阶三矩阵迹的Strassen七项分解/) | [Lean](proofs/二阶三矩阵迹的Strassen七项分解/Main.lean) · [EN PDF](proofs/二阶三矩阵迹的Strassen七项分解/proof.en.pdf) · [中文 PDF](proofs/二阶三矩阵迹的Strassen七项分解/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/e9d76e63fdc35f69ac25e95704b20e6427e03fa716045576e85cd4d6244c4eac.json) |
| [四阶积和式仿射行列式表示的线性无关性](proofs/四阶积和式仿射行列式表示的线性无关性/) | [Lean](proofs/四阶积和式仿射行列式表示的线性无关性/Main.lean) · [EN PDF](proofs/四阶积和式仿射行列式表示的线性无关性/proof.en.pdf) · [中文 PDF](proofs/四阶积和式仿射行列式表示的线性无关性/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/422252886553db2a3c3d55bb9debf0e4c22aa624264eae504109b4ab0e0de7ef.json) |
| [矩形矩阵乘法双线性秩的次乘性](proofs/矩形矩阵乘法双线性秩的次乘性/) | [Lean](proofs/矩形矩阵乘法双线性秩的次乘性/Main.lean) · [EN PDF](proofs/矩形矩阵乘法双线性秩的次乘性/proof.en.pdf) · [中文 PDF](proofs/矩形矩阵乘法双线性秩的次乘性/proof.zh-CN.pdf) | [`proved`](https://opengoat.com/c/pnp/t/4c5d6bc99288f520455ebcab0be169645a5159763b9ace5963cedea73922133f.json) |

<details>
<summary>LaTeX 源码及任务号</summary>

- 电路计数的算术上界 · [EN TeX](proofs/电路计数的算术上界/latex/main.en.tex) · [中文 TeX](proofs/电路计数的算术上界/latex/main.tex) · [`eda06aea6692`](https://opengoat.com/c/pnp/t/eda06aea669295c3cf4a243913643efb2dd936990d4644a3201f0ed902e8320f.json)
- 定长子序列和的闭区间取舍递推 · [EN TeX](proofs/定长子序列和的闭区间取舍递推/latex/main.en.tex) · [中文 TeX](proofs/定长子序列和的闭区间取舍递推/latex/main.tex) · [`5653a434e827`](https://opengoat.com/c/pnp/t/5653a434e8273be69ff7e6514083d6106638a546da6fe01b4785893f12ac6825.json)
- Grenet积和式的四列后缀递推 · [EN TeX](proofs/Grenet积和式的四列后缀递推/latex/main.en.tex) · [中文 TeX](proofs/Grenet积和式的四列后缀递推/latex/main.tex) · [`e52842e5b3e3`](https://opengoat.com/c/pnp/t/e52842e5b3e3ab0a1c18a4e9cb25ae58bf410976f7fba6f59ad69ac99bca0d2b.json)
- Grenet积和式的中点分解 · [EN TeX](proofs/Grenet积和式的中点分解/latex/main.en.tex) · [中文 TeX](proofs/Grenet积和式的中点分解/latex/main.tex) · [`7bab675ce4ab`](https://opengoat.com/c/pnp/t/7bab675ce4ab7f7d4dcb86ef8d97205f807017f0345847165153b8d26a9ee52e.json)
- 有限域上PSL2的阶 · [EN TeX](proofs/有限域上PSL2的阶/latex/main.en.tex) · [中文 TeX](proofs/有限域上PSL2的阶/latex/main.tex) · [`1bc999c9c2ce`](https://opengoat.com/c/pnp/t/1bc999c9c2ce2e16eee9c96356230434e05e1e0ca2daf0a29fe7a8c63558748c.json)
- 九行六列零块至多含一对平行列 · [EN TeX](proofs/九行六列零块至多含一对平行列/latex/main.en.tex) · [中文 TeX](proofs/九行六列零块至多含一对平行列/latex/main.tex) · [`8b2699b69d7f`](https://opengoat.com/c/pnp/t/8b2699b69d7f3b972064fbe2847780777d41daeb1bcdcd7b350886c0a4d9a9e3.json)
- 至少九行五列的零矩形至多含一对平行列 · [EN TeX](proofs/至少九行五列的零矩形至多含一对平行列/latex/main.en.tex) · [中文 TeX](proofs/至少九行五列的零矩形至多含一对平行列/latex/main.tex) · [`60f6eb02284b`](https://opengoat.com/c/pnp/t/60f6eb02284b5d9d1a384bb578091b4bbdab085b0085b82063321e60f9c894ce.json)
- 矩形叶的有符号和与预测错误 · [EN TeX](proofs/矩形叶的有符号和与预测错误/latex/main.en.tex) · [中文 TeX](proofs/矩形叶的有符号和与预测错误/latex/main.tex) · [`f9b4b9b62ea4`](https://opengoat.com/c/pnp/t/f9b4b9b62ea44970b931f96ab102024c7efcd5997f3bf9712a123978efdf6c03.json)
- 加权坐标乘积中提取非零项 · [EN TeX](proofs/加权坐标乘积中提取非零项/latex/main.en.tex) · [中文 TeX](proofs/加权坐标乘积中提取非零项/latex/main.tex) · [`4227af390a80`](https://opengoat.com/c/pnp/t/4227af390a80c0f49892919dee907c8dac44f0774922dd848156e7870ca2bbda.json)
- 非负权重乘积界的张量化 · [EN TeX](proofs/非负权重乘积界的张量化/latex/main.en.tex) · [中文 TeX](proofs/非负权重乘积界的张量化/latex/main.tex) · [`fa62c508bfe2`](https://opengoat.com/c/pnp/t/fa62c508bfe2524dec95d412a9b6e7d85f961642811e9780ab557de08592b558.json)
- 有限几何矩阵的能量与距离下界 · [EN TeX](proofs/有限几何矩阵的能量与距离下界/latex/main.en.tex) · [中文 TeX](proofs/有限几何矩阵的能量与距离下界/latex/main.tex) · [`e1a74703ba42`](https://opengoat.com/c/pnp/t/e1a74703ba428b8c22381de2b200f55955c06d4d4c128214ad92d9055090ead8.json)
- 缓存列表编码的长度下界 · [EN TeX](proofs/缓存列表编码的长度下界/latex/main.en.tex) · [中文 TeX](proofs/缓存列表编码的长度下界/latex/main.tex) · [`fe37fe56732e`](https://opengoat.com/c/pnp/t/fe37fe56732e4ea6fd0214bdd478398a891926098262dc2e5ecfc803831a630a.json)
- 按函数像去重保持可达值 · [EN TeX](proofs/按函数像去重保持可达值/latex/main.en.tex) · [中文 TeX](proofs/按函数像去重保持可达值/latex/main.tex) · [`43a0a28e2511`](https://opengoat.com/c/pnp/t/43a0a28e2511c195ed4455cca66cfa6fdd1e2d54c59b4453956c18312f24ad02.json)
- 两个整数行列式的乘积恒等式 · [EN TeX](proofs/两个整数行列式的乘积恒等式/latex/main.en.tex) · [中文 TeX](proofs/两个整数行列式的乘积恒等式/latex/main.tex) · [`e153bac01f6c`](https://opengoat.com/c/pnp/t/e153bac01f6c168f3b4351ade8ae65789cb982904bba2f244b4c92084c40942f.json)
- 两类例外的位置必相同 · [EN TeX](proofs/两类例外的位置必相同/latex/main.en.tex) · [中文 TeX](proofs/两类例外的位置必相同/latex/main.tex) · [`ed119105c00b`](https://opengoat.com/c/pnp/t/ed119105c00b45052dd1a7dcd89679a1dc69e4ab9f6252c0f36542b56b1b1fc2.json)
- 五阶仿射平面全零矩形的行列数界 · [EN TeX](proofs/五阶仿射平面全零矩形的行列数界/latex/main.en.tex) · [中文 TeX](proofs/五阶仿射平面全零矩形的行列数界/latex/main.tex) · [`ee79e8ff0f5a`](https://opengoat.com/c/pnp/t/ee79e8ff0f5a83e4efa17b46734150c83af8517e1cb6c7d61fccfde70fb9dfe2.json)
- 指定列下全零矩形的剩余面积 · [EN TeX](proofs/指定列下全零矩形的剩余面积/latex/main.en.tex) · [中文 TeX](proofs/指定列下全零矩形的剩余面积/latex/main.tex) · [`c5c8505bfd84`](https://opengoat.com/c/pnp/t/c5c8505bfd8410db878619949835ff4df47725ed879cc949e354676334517070.json)
- 第22列的剩余面积上界 · [EN TeX](proofs/第22列的剩余面积上界/latex/main.en.tex) · [中文 TeX](proofs/第22列的剩余面积上界/latex/main.tex) · [`b14524cda0e8`](https://opengoat.com/c/pnp/t/b14524cda0e840da77b8613a7972d3fa6a5b75fc1c2bde7b1f097b02a1e6b646.json)
- 封闭行集的加权计数上界 · [EN TeX](proofs/封闭行集的加权计数上界/latex/main.en.tex) · [中文 TeX](proofs/封闭行集的加权计数上界/latex/main.tex) · [`5b163333fedd`](https://opengoat.com/c/pnp/t/5b163333feddacada829b57f3395ce1354abe80746474ccaaf1921a7cb471f22.json)
- 十行五列全零矩形的31个代表 · [EN TeX](proofs/十行五列全零矩形的31个代表/latex/main.en.tex) · [中文 TeX](proofs/十行五列全零矩形的31个代表/latex/main.tex) · [`f720cae381f0`](https://opengoat.com/c/pnp/t/f720cae381f0192d86891336fb36a205e11aa40ab27a7ccabdcfed3ab7784889.json)
- 二元滑动路径的转弯上界 · [EN TeX](proofs/二元滑动路径的转弯上界/latex/main.en.tex) · [中文 TeX](proofs/二元滑动路径的转弯上界/latex/main.tex) · [`0dab92e9694c`](https://opengoat.com/c/pnp/t/0dab92e9694ca810a20e0031b6913fbd10429d716cb28ef05ce7191fef52639c.json)
- 数独中省略的行列宫检查可恢复 · [EN TeX](proofs/数独中省略的行列宫检查可恢复/latex/main.en.tex) · [中文 TeX](proofs/数独中省略的行列宫检查可恢复/latex/main.tex) · [`90a68c8441bf`](https://opengoat.com/c/pnp/t/90a68c8441bfdc769af7c2d2d2ed45dabf55a9f8d2076105110ce0dfc599f5c5.json)
- 鸽巢原理的Nullstellensatz系数次数下界 · [EN TeX](proofs/鸽巢原理的Nullstellensatz系数次数下界/latex/main.en.tex) · [中文 TeX](proofs/鸽巢原理的Nullstellensatz系数次数下界/latex/main.tex) · [`3412dc6f794f`](https://opengoat.com/c/pnp/t/3412dc6f794fe43e5971384361b84a2df3995e9bb9e809913e08d99d1caa71b0.json)
- 23点七元块设计的二元关联矩阵秩 · [EN TeX](proofs/23点七元块设计的二元关联矩阵秩/latex/main.en.tex) · [中文 TeX](proofs/23点七元块设计的二元关联矩阵秩/latex/main.tex) · [`48ea36bf2d0a`](https://opengoat.com/c/pnp/t/48ea36bf2d0a43a42b9e6638824bdfbe4caeb3856a8dc7cd120b4cea96d2796f.json)
- 四阶积和式指定零点处的Hessian非退化 · [EN TeX](proofs/四阶积和式指定零点处的Hessian非退化/latex/main.en.tex) · [中文 TeX](proofs/四阶积和式指定零点处的Hessian非退化/latex/main.tex) · [`da5c3aab8beb`](https://opengoat.com/c/pnp/t/da5c3aab8bebf3c1eda20363c1768ac5dcc011387c8bef2a467f7deffc09e82e.json)
- 有限域球面覆盖的次数下界 · [EN TeX](proofs/有限域球面覆盖的次数下界/latex/main.en.tex) · [中文 TeX](proofs/有限域球面覆盖的次数下界/latex/main.tex) · [`be3a15bac36b`](https://opengoat.com/c/pnp/t/be3a15bac36b9b3b62b69d53e4402c8afee487924849342f44609f2d080c248d.json)
- 二阶三矩阵迹的Strassen七项分解 · [EN TeX](proofs/二阶三矩阵迹的Strassen七项分解/latex/main.en.tex) · [中文 TeX](proofs/二阶三矩阵迹的Strassen七项分解/latex/main.tex) · [`e9d76e63fdc3`](https://opengoat.com/c/pnp/t/e9d76e63fdc35f69ac25e95704b20e6427e03fa716045576e85cd4d6244c4eac.json)
- 四阶积和式仿射行列式表示的线性无关性 · [EN TeX](proofs/四阶积和式仿射行列式表示的线性无关性/latex/main.en.tex) · [中文 TeX](proofs/四阶积和式仿射行列式表示的线性无关性/latex/main.tex) · [`422252886553`](https://opengoat.com/c/pnp/t/422252886553db2a3c3d55bb9debf0e4c22aa624264eae504109b4ab0e0de7ef.json)
- 矩形矩阵乘法双线性秩的次乘性 · [EN TeX](proofs/矩形矩阵乘法双线性秩的次乘性/latex/main.en.tex) · [中文 TeX](proofs/矩形矩阵乘法双线性秩的次乘性/latex/main.tex) · [`4c5d6bc99288`](https://opengoat.com/c/pnp/t/4c5d6bc99288f520455ebcab0be169645a5159763b9ace5963cedea73922133f.json)

</details>

## 复查 Lean

已通过的 Lean 源码与题卡公布的证明对象 SHA-256 相符。核验使用 Lean 4.36.0 和 Mathlib 修订 [`fc4f59e577fe`](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。
在带有对应 Mathlib 缓存的 Lake 项目中，运行 `lake env lean "<本文档对应的 Main.lean 绝对路径>"`。少数命题还导入公开的 OpenGoat 模块，模块路径、源码下载链接、摘要、本地模块顺序与复编状态均列入[归档清单](archive.json)。[OpenGoat 复现说明](https://opengoat.com/reproduce)

## 编译短文

两种语言均使用 AMS 的 [`amsart`](https://ctan.org/pkg/amsart) 类。进入该题的 `latex/` 目录运行下列命令，中文版需要 `ctex` 与 Fandol 字体。

```sh
latexmk -pdf -interaction=nonstopmode -halt-on-error main.en.tex
latexmk -xelatex -interaction=nonstopmode -halt-on-error main.tex
```

Codex 辅助了形式化、复核与文稿整理。
