# B02 复跑｜确定旧词和撤回旧判断之间差了什么？

[首轮](interpretations/parse-forest/README.md) · [缺口](GAP.md) · [第二支](interpretations/public-commitment/README.md) · [源码](interpretations/public-commitment/Model.lean) · [复编与公理](interpretations/public-commitment/BUILD.md)

首轮排除了以“所”开头的宾语。这次把“所有案例”放回词表。“他在研究所”这五个字尚未收束时，两种“在”都还可能；接“有”或“工”才分开。若五字后直接收到句终信号，小词表只容许处所义（`sixthOrEnd`）。所以“没读到下一字”不能代替“句子已结束”。

**新增的区别。** 把合法候选与公开暂判分开后，强制在共享前缀上表态且两句最后都答对，才会逼出至少一次改判（`forcedCorrectRevises`）。撤掉强制条件，谨慎读者可以在每一个合语法的前缀上都不留下错误承诺。另一位读者的所有终判都跟他相同，却在“研究所工作”上真的改过口（`sameEndDifferentHistory`）。

**边界。** 这给出了迫使公开改判的一组条件，不是说只有被迫表态才会改判。它也没有替原文决定意义的回溯是否必须包含一次撤回。第六字足以区分这两种续写，只在给出的语法片段内成立。新旧两支使用的词表不同，不能合并为同一套语法的结论。

首轮源码和核验快照均未改动。
