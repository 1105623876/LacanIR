# 跨案例实验 · Experiments

[中文首页](../README.md) · [English](../README.en.md) · [首辑案例](../cases/README.md)

这里的 Lean 模块可以互相引用，直接复用首辑的定义。研究笔记按问题组织，每篇都列出原文、翻译选择、证明和反例。点击文件名可读证明。

## [说出全部记录的那一次，算在里面吗？](../docs/enunciation.zh.md)

| 问题 | Lean |
|---|---|
| 一次言说能指认自己，还能用自己作材料吗？ | [Acts](Acts.lean) · [Provenance](Provenance.lean) |
| 在 ω 处读完整份档案和在 ω 处作出报告，有何不同？ | [Omega](Omega.lean) · [Actual](Actual.lean) |
| 无例外在什么条件下能推出非全？删去哪一次报告会失去全体？ | [Whole](Whole.lean) · [Boundary](Boundary.lean) |
| 谁能担保一句话？若每条增长链都能被收录，会发生什么？ | [Authority](Authority.lean) · [Diagonal](Diagonal.lean) |

## [读回原文以后，哪些结论还站得住？](../docs/cross-case.zh.md)

| 问题 | Lean |
|---|---|
| 每次都说不完，是否有某一件事永远说不出？ | [HalfSaying](HalfSaying.lean) |
| 两套筛选恰好重合五张图，为什么还认不出第五种话语？ | [Discourse](Discourse.lean) |
| 拆解、例外和配对各需要哪些条件？ | [Freedom](Freedom.lean) · [Exception](Exception.lean) · [Relations](Relations.lean) |
| 哪些欲望模型可以区分？哪些证明可以删掉拉康术语？ | [Desire](Desire.lean) · [BlindSpots](BlindSpots.lean) |

## 复现 · Run from the repository root

```sh
python3 experiments/check.py
python3 experiments/check.py Whole Discourse
```

[检查脚本](check.py) 编译全部实验，也可以按模块名选择并自动编译依赖。临时文件在检查后移除。原始案例由 [首辑验证器](../scripts/verify.py) 单独检查。

The first command checks every experiment. The second checks the named modules and their imports. The research notes are in Chinese. CI covers the original cases only.
