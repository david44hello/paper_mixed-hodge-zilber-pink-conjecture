# Comparator Verification

This folder contains the independent `lake comparator` challenge file (`Challenge.lean`, importing only `MixedHodgeZP.Defs.*`), `comparator.json`, and `lakefile.toml` for checking all 38 declarations in `MixedHodgeZP/Paper/Statements.lean` against Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## How to verify

Stage a fresh working directory combining the sibling `lean/` and `comparator/` directories with the pinned Lean `v4.35.0` packages:

```bash
workdir=$(mktemp -d)
cp -a lean/MixedHodgeZP lean/MixedHodgeZP.lean lean/lean-toolchain lean/lake-manifest.json "$workdir"/
cp -a comparator/Challenge.lean comparator/comparator.json comparator/lakefile.toml "$workdir"/
cd "$workdir"
# Provide .lake/packages matching lake-manifest.json (for example via lake exe cache get or a hard-linked local pool), then run:
lake comparator
lake comparator --paranoid
```

For standalone NanoDa 0.4.32 verification, configure `external_kernels.nanoda` in `comparator.json` to point to `nanoda_bin` (version 0.4.32) with `enable_nanoda` set to `false`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `../LICENSE`.
