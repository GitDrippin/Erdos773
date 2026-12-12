# Verifying the fixed power saving

The compared declarations are listed in [comparator.json](comparator.json). Read [Challenge.lean](Challenge.lean) independently of the proof. The original closed theorem in [Main.lean](Unconditional773/Main.lean) is

```lean
theorem unconditional : Target :=
  power_from_cube Cube.cube_goal Recovery.recovery_goal model_verified
```

All names here are relative to `IndependentPowerAudit`. [IndependentPowerAudit.lean](Erdos773/IndependentPowerAudit.lean) defines `Target`, `δ`, `F`, `squares`, `Sidon` and the other propositions. [Solution.lean](Solution.lean) re-exports Main and proves `four_distinct_roots`. The solution never imports the Challenge.

## Build and inspect

Use Git, Elan and an extracted copy of this directory. Run commands from the directory containing `lakefile.toml`. Start with a fresh copy to exclude stale project objects. Dependency setup requires network access on a new machine. The proof needs no AI service.

```sh
sha256sum --check SHA256SUMS
elan toolchain install leanprover/lean4:v4.37.0-rc1
lake exe cache get
lake build Challenge Solution
lake env lean Checks.lean
```

The checksum command uses GNU coreutils to verify every other file in the package against `SHA256SUMS`. The Lean toolchain is `v4.37.0-rc1` at `0b77e12952ad39077d80d8bd6b66d601f225c321`. Mathlib is pinned to `31ce06eaadf4a200c0e1407c5f10953cf606b8f8`, which specifies the same Lean release. [lake-manifest.json](lake-manifest.json) locks all nine Git packages. Use the supplied pins for reproduction.

`lake build` alone targets `Solution`. `Challenge` has four intentional proof placeholders. All four Solution declarations should display only `[propext, Classical.choice, Quot.sound]`. [Checks.lean](Checks.lean) imports the proved interface separately. It checks sorted pairs, two small examples, the maximum, the exact decimal denominator, positivity and the negated lower bound. Its alternate proof of the uniform bound starts from `unconditional`.

## Run Comparator

Use Linux with Git, `env`, bubblewrap and permission to create unprivileged namespaces. For a direct comparison from source, use a separate clean copy with no pre-existing `.lake` and the pinned toolchain. Dependency resolution and building Mathlib may take time.

```sh
lake comparator --config comparator.json
```

A successful run exits zero. The following alternative retains the exports for independent replay. Run it in Bash in the **built** copy. The targets reproduce Lake's quotient, theorem, axiom and primitive lists for this toolchain. The export files can be large and belong under `.lake`.

```bash
set -euo pipefail
out="$PWD/.lake/replay"
mkdir -p "$out"
targets=(
  Quot Quot.mk Quot.lift Quot.ind
  IndependentPowerAudit.unconditional
  IndependentPowerAudit.explicit_bound
  IndependentPowerAudit.no_almost_full
  IndependentPowerAudit.four_distinct_roots
  propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
  Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
  Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
  semiOutParam outParam
)
lake env leanexport Challenge -- "${targets[@]}" > "$out/Challenge.ndjson"
lake env leanexport Solution -- "${targets[@]}" > "$out/Solution.ndjson"
lake comparator --config comparator.json \
  --challenge-from-export "$out/Challenge.ndjson" \
  --solution-from-export "$out/Solution.ndjson" --json
```

In export mode, look for `sandboxed: true`, overall `accepted` and `success` for statement comparison, axiom checking and the default Lean kernel. Lake marks its own build and export steps as skipped because it receives those files as inputs. This mode checks the supplied exports. Generate them from the sources under review and keep them unchanged between checkers.

## Independent replay

The [Palomar checker pins](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/checker-revisions.json) consulted on 12 December 2026 select the **4.37.0-rc2** Linux checkers for this **4.37.0-rc1** project. Keep the compiler, exporter, Comparator and NanoDa on rc1. On Linux x86-64, obtain the [official rc2 release archive](https://github.com/leanprover/lean4/releases/tag/v4.37.0-rc2). With Bash, `curl` and a zstd-capable GNU tar, continue in the same shell.

```bash
(
  cd "$out"
  archive=lean-4.37.0-rc2-linux.tar.zst
  curl -fL "https://github.com/leanprover/lean4/releases/download/v4.37.0-rc2/$archive" -o "$archive"
  echo "21f6c1950765a2fcfd34d9925904fe0032f85ca0601df147037b38b3fe0a1ce6  $archive" | sha256sum -c -
  tar --zstd -xf "$archive" --strip-components=2 \
    lean-4.37.0-rc2-linux/bin/con-ron lean-4.37.0-rc2-linux/bin/con-leche
  echo 'ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de  con-ron' | sha256sum -c -
  echo '4f427da707e247bb9fc63e67ec92fdde3dd73a172d3945af84bec56485324f06  con-leche' | sha256sum -c -
  ./con-ron --verified --jobs=4 Solution.ndjson
)
```

A rejection fails verification. If con-ron cannot decide for a documented resource or feature limit, use `"$out/con-leche" --verified --jobs=4 "$out/Solution.ndjson"`. For the advisory NanoDa check, use Python 3 and the pinned Lean installation.

```bash
python3 - "$out" <<'PY'
import json, pathlib, sys
out = pathlib.Path(sys.argv[1])
cfg = dict(use_stdin=False, export_file_path=str(out / "Solution.ndjson"),
           permitted_axioms=["Classical.choice", "Quot.sound", "propext"],
           unpermitted_axiom_hard_error=False, num_threads=4,
           nat_extension=True, string_extension=True)
(out / "nano.json").write_text(json.dumps(cfg), encoding="utf-8")
PY
lake env nanoda_bin "$out/nano.json"
```

## Local verification record

On 12 December 2026 the packaged Lean sources were built in a separate working directory on Windows x86-64. All project objects were compiled from source. Existing Mathlib and dependency build caches were reused after checking the Git revisions and Mathlib lockfile. The Challenge was also compiled separately with only Lean and the pinned dependencies available. The checked import closure comprised 3,817 imported modules from Lean and the Mathlib dependency set. There were no local proof imports.

| Check | Result |
| --- | --- |
| Source comparison | Proof bodies from all 191 research modules retained in 14 topic modules. The nine Challenge definitions agree with the proved side. |
| Lean build | Both libraries built. All 396 axiom reports were within the allowed set. Nine style warnings in Signals and Recovery concern unused names, a simp argument and tactic syntax. |
| Standalone consumer | All nine additional axiom reports passed. |
| Linux Comparator under bubblewrap | Accepted all four statements, checked permitted axioms and passed default kernel replay. |
| Pinned con-ron under bubblewrap | Accepted 75,258 declarations in verified mode. No fallback needed. |
| NanoDa under bubblewrap | Accepted the same Solution export. |
| Controls | Comparator accepted a matching pair and rejected a changed statement, a forbidden axiom and an ill-typed proof. Both independent checker binaries and NanoDa accepted the valid control and rejected the ill-typed one. |

The Linux checks ran in Ubuntu under WSL using the separately generated Windows exports. The two exports had the following SHA-256 values before and after replay. They identify this run. Rebuilds on another system may serialize declarations differently.

```text
130ef9d27310a11c706a6ee1e28893a1415b1bee17ce1a13a154497e4e12174b  Challenge.ndjson
5b1a6dbe18701ffdb1d5a202687578e8fefad5905f31bafb15f058578afbed48  Solution.ndjson
```

The [metadata](formalization.yaml) passed the upstream [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json) and local checks of Palomar's required fields. The [Apache-2.0 license](LICENSE) matches the [Apache standard text](https://www.apache.org/licenses/LICENSE-2.0.txt) after whitespace normalization. The source and archive checks cover regular files, module headers, physical line counts, paths, dependency pins and artifact exclusions.

These are local results. A fresh public checkout, official license detection, protected registry builds, Verso rendering and Palomar editorial review remain outside this run. See the [submission instructions](https://palomar-registry.org/how-to-submit) and [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md).
