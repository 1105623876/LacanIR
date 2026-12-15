# 复现与历史记录 · Reproducing the checks

[中文首页](../../README.md) · [English](../../README.en.md) · [案例索引 · Cases](../../cases/README.md)

## 本地运行 · Local checks

在仓库根目录使用 Python 3.9+ 和 [lean-toolchain](../../lean-toolchain) 指定的 [Lean 4.36.0](https://github.com/leanprover/lean4/releases/tag/v4.36.0)。Python 只用标准库。可以用 elan 管理版本，也可以把本机对应的官方发行包解压至 Git 忽略的 `.toolchains/`。

Run from the repository root with Python 3.9+ and the pinned Lean release. The verifier uses the Python standard library. Use elan or unpack the official release for your platform under `.toolchains/`.

```sh
python3 scripts/verify.py
python3 experiments/check.py
python3 scripts/verify.py --case not-all
python3 scripts/verify.py --case a04-four-discourses
python3 scripts/verify.py --lean /path/to/bin/lean
```

选择顺序为显式指定的 `--lean`、项目内唯一匹配的 `.toolchains/lean-<version>-*/bin/lean`、最后是 `PATH` 下的 `lean`。所有入口都核对版本。单案使用 [cases/](../../cases/README.md) 下的目录名。

Compiler precedence is an explicit `--lean` path, a unique matching project-local binary, then `lean` on `PATH`. The version check applies in every case. Pass the case directory name to `--case`.

## 检查范围 · Coverage

- **预实验 / Pilots**　[拼接器](../../scripts/pilots.py) 按各案 `CHECK.json` 指定的顺序拼回源码，核对 SHA-256，编译并打印列出定理的公理依赖。Each manifest fixes the byte order, digest and names to audit with `#print axioms`.
- **独立文件 / Standalone files**　[验证器](../../scripts/verify.py) 递归检查每个案例里的 `.lean` 文件，关闭自动隐式参数。所有编译均将警告视为错误。Every standalone file runs with `-DautoImplicit=false`. Warnings fail the build, including in the assembled pilots.
- **跨案例实验 / Cross-case experiments**　[实验检查器](../../experiments/check.py) 递归查找 `experiments/` 下的 `.lean` 文件，在临时目录按模块依赖顺序编译。无参数时检查全部实验。The experiment checker discovers every Lean file under `experiments/` recursively and builds imports in a temporary directory. Run it without arguments to check the full set.
- **计数 / Counts**　初版的 3 份拼接源码与 31 个独立文件覆盖 24 案。「非全」中的两个文件既参与拼接又单独编译。The initial 31 standalone files include two from the not-all pilot and 29 from the 21 subsequent cases. File counts and case counts differ.

[GitHub Actions](../../.github/workflows/ci.yml) 在 push、pull request 和手动触发时依次执行前两条命令。案例或实验任一步失败，整个检查都会失败。升级 Lean 时同步更新版本文件与工作流里的 Linux 压缩包 SHA-256，校验值见[官方发行包列表](https://github.com/leanprover/lean4/releases/expanded_assets/v4.36.0)。

CI runs the first two commands on pushes, pull requests and manual dispatch. Both steps must pass. When upgrading Lean, update the toolchain file and the Linux archive checksum in the workflow together.

## 研究记录 · Evidence

[预实验日志 · Pilot log](pilots.txt) 和 [首辑报告 · First series](first-series.json) 保存了最初 Linux 环境的结果。日常验证不覆盖这两份记录。These files record the original Linux runs. A fresh check leaves them intact.

若要生成一册中文逐案笔记，先把当前结果写到新文件。`--output` 的 JSON 只收录后续独立案例，预实验的公理审计打印到终端。The optional JSON report covers the non-pilot cases for the Chinese casebook. Pilot audits go to standard output.

```sh
python3 scripts/verify.py --output /tmp/lacanir-report.json
python3 scripts/render_notes.py /tmp/lacanir-report.json /tmp/lacanir-notes.md
```
