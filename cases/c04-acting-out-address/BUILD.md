# C04 核验记录

从本案目录执行，PATH 中的 `lean` 为下列版本。源码仅导入 `Init`，末尾逐条执行 `#print axioms`。三条命令退出码均为 0。

```text
$ lean --version
Lean (version 4.36.0, x86_64-unknown-linux-gnu, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)
$ sha256sum interpretations/stage-route/Model.lean
fa7ed4822dede5dc2bbc796b92d7b8f25ceaf79adb200c05935db8b1acbf3190  interpretations/stage-route/Model.lean
$ lean -DwarningAsError=true -DautoImplicit=false interpretations/stage-route/Model.lean
'C04.uptakeNeedsRoute' does not depend on any axioms
'C04.routeSwitch' depends on axioms: [propext]
'C04.applauseControl' does not depend on any axioms
'C04.noRouteReader' depends on axioms: [propext]
'C04.uptakeSwitch' does not depend on any axioms
'C04.noUptakeReader' does not depend on any axioms
```

**舍弃的做法。** 若把朝向直接写成掌声的函数，就不能比较同样沉默的两场。改以桌子至托盘、托盘至评判者两段路线独立计算。

**限制。** 仅检验虚构舞台路由、表面反馈及猜中收件人的关系。模型没有欲望理论，也不构成任何临床认定。
