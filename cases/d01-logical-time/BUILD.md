# D01 核验记录

[案例](README.md) · [两套解释的评议](GAP.md)

从仓库根目录运行。两份独立文件均只使用 Lean 自带环境，开启警告即错误，关闭自动隐式参数。下列输出来自本地完整核验报告中 D01 的两份编译记录。

~~~sh
python3 -B scripts/verify.py --case d01-logical-time
python3 -B scripts/verify.py
~~~

~~~text
Lean (version 4.36.0, arm64-apple-darwin24.6.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, Release)

723c7b915aac1c7716cf5d7d5f90f250af105515844974c08c4d676449b495ca  interpretations/rounds/Model.lean
'Deadlines.alternative' depends on axioms: [propext, Quot.sound]
'Deadlines.shift' depends on axioms: [propext, Quot.sound]
'Deadlines.threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deadlines.bounds' depends on axioms: [propext]
'Deadlines.survivors' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deadlines.exit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deadlines.perfect' depends on axioms: [propext, Classical.choice, Quot.sound]
'Deadlines.noDeadline' depends on axioms: [propext, Quot.sound]

73688c677aa3723044322783807cbbf766aa0c15547b64616eabead7f1ccee02  interpretations/suspensions/Model.lean
'Suspensions.each' depends on axioms: [propext]
'Suspensions.alternative' depends on axioms: [propext, Quot.sound]
'Suspensions.movement' depends on axioms: [propext, Quot.sound]
'Suspensions.test' depends on axioms: [propext, Quot.sound]
'Suspensions.firstOpen' depends on axioms: [propext, Quot.sound]
'Suspensions.possible' depends on axioms: [propext, Quot.sound]
'Suspensions.criterion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.publicRecord' depends on axioms: [propext, Quot.sound]
'Suspensions.oneLeft' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.finished' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.anticipation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.sameDisplay' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.sparse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.repeatOne' depends on axioms: [propext, Quot.sound]
'Suspensions.publicCollapse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Suspensions.stronger' depends on axioms: [propext]
~~~

两份文件合计 24 条定理与引理，逐条检查了证明依赖。此记录仅覆盖形式证明，文本解释的限制见[评议](GAP.md)。
