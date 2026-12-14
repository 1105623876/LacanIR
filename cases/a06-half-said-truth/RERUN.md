# A06 复跑｜五例能补齐，追问却可以继续

[首轮](interpretations/reserved-direction/README.md) 中，拼合两次发言的不同栏位，得不到原来任何一次发言。[异议](GAP.md) 追问：为何不能给同一次发言附一个编号？

**可以，而且三个编号足够，两个不够。** [复跑](interpretations/nested-use/README.md) 在原五例上逐项恢复两栏，构成对「没有其他办法补齐」的反例（`recoverBothFields`、`oneBitNotEnough`）。

另立嵌套说明模型后，补一句确实能解释原话。若目标还包括说明自身的用途，每次新增的说明又可被认真说出或当例句使用；在这个条件下，每个有限深度都仍有同文异用的两例。只限制**最后一层**必须认真使用，允许此前所有言说，整段就能还原（`oneModeCloses`）。

所以这次得到的是两种目标和一项关键前提，不是「真理总有另一半不可说」的证明。用途与言说位置的距离、这种新问题是否触及真理本身，仍须回到原文。[独立复现](interpretations/nested-use/BUILD.md)
