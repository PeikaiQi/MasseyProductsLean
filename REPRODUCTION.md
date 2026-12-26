# Reproducing the checks

Work at the root of a new extracted copy. [Build measurements](audit/build-report.md) distinguish work actually repeated from the commands offered for other systems. Source filenames and project-relative imports are significant. A single project uses Lean v4.33.1 at commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6 throughout.

## What the checks require

The recorded verification is independent of the manuscript and any research-agent installation. Run `python3 scripts/check_release.py` in the root to validate the source inventory and evidence without downloads. Permission to use the upstream sources is a separate prerequisite for compiling. Read [the source review](INTERFACES.md) before retrieval. On a Linux host the recommended historical route is section 3, first option. The portable source route is available where namespaces are unavailable. The external builder uses read-only host mounts for path consistency and is not a general security sandbox. Use a clean disposable host.

GitHub Actions runs only `python3 scripts/check_release.py --tracked` after checkout. It does not retrieve or compile arithmetic sources, install Lean or replay proofs. The remaining steps describe local verification for users authorized to use the historical dependency.

## 1. Choose the environment

Use 64-bit Linux, Git, Python 3.10 or newer with the standard library, and Elan. The exact historical object route also uses Bubblewrap with user namespaces enabled. Keep this checkout and the Lean installation outside /tmp for that route. Use a disposable unprivileged working environment. The public dependencies are executable build inputs. No OpenAI client, API key, research agent checkout or manuscript is needed. Avoid passing credentials to any build. A minimal shell can be started in place with the following command.

```sh
env -i HOME="$HOME" PATH="$HOME/.elan/bin:/usr/bin:/bin" LANG=C.UTF-8 /bin/bash --noprofile --norc
```

For an archive with a separately supplied digest, verify that digest before extraction. For a Git checkout, verify the selected revision and run `python3 scripts/check_release.py --tracked`. From MasseyProductsLean run

```sh
sha256sum -c SHA256SUMS
elan toolchain install leanprover/lean4:v4.33.1
lean --version
lake --version
```

Skip installation when the exact native release is on PATH. For a native distribution put its bin directory first on PATH. Keep the pinned manifest. Do not run an update. The checksum list detects changes relative to this copy. It does not authenticate the author.

## 2. Acquire sources

Read [the terms and unresolved permissions](DEPENDENCIES.md) first. Fetch from the original public source, selecting files by name and verifying their hashes.

```sh
python3 scripts/fetch.py
lake exe cache get
sha256sum -c SHA256SUMS
```

An equivalent option for an existing authorized source snapshot is `python3 scripts/fetch.py --source /path/to/upstream-checkout`. The supplied directory must contain src. The script only writes verified files into .external/src. It declines to overwrite differing bytes. The upstream tar stream may be much larger than the selected files. All 809 GroundTheory and 13 Development sources are used without patching.

Lake materializes the Git revisions specified by the manifest and Mathlib's cache command provisions compiled dependencies. An offline reviewer can instead supply the nine matching clean Git checkouts, with their corresponding builds, under .lake/packages. The build driver checks HEAD and tracked Lean differences. `python3 scripts/check_cache.py` additionally checks every recorded cache byte against the review build. This last test is optional on independently rebuilt caches. A mismatch means that the historical cache identity is unverified. Start from a new checkout or inspect the changed dependencies before relying on them.

## 3. Build one of two ways

### Reconstruct the exact historical arithmetic cache on Linux

```sh
python3 scripts/external.py --jobs 4
python3 scripts/build.py --cached-external --resume
```

Use a smaller positive job count for lower concurrency. The first command builds the entire external closure in dependency order. [Per-module options](ground.options.json) preserve the original options on 442 modules and higher elaboration limits on 380. The latter raise maxHeartbeats from 4000000 to 8000000 and set synthInstance.maxHeartbeats to 260000. These are compilation settings. No arithmetic hypothesis changes. Some Lean object files embed the name of their input source. The command mounts the checked sources read-only at /tmp inside a new mount namespace to reproduce the historical input paths. The host /tmp is unchanged. The build writes into .lake/build/lib/lean and keeps restart records in .audit. It checks every external object against [the lock](ground.lock.json). The second command rejects missing or mismatched cache files. No private external binaries need to be distributed.

### Portable serial source build

In a separate empty build directory containing the same checkout and prepared dependencies, run

```sh
python3 scripts/build.py --resume
```

This route compiles the 822 external sources and the project files in a single serial traversal. It uses the higher elaboration limits uniformly and ordinary relative paths. It does not demand byte identity with the historical objects. Switching modes requires a clean build directory. Resume only a trusted interrupted run with the same configuration. For changed dependencies, rebuild in a fresh copy. The TOML also describes the Lake libraries, but the reference procedure uses a small Python driver for explicit module ordering, memory control, hashing and resumability.

## 4. Verify independently

```sh
lake env lean -j1 Solution.lean
python3 scripts/audit.py
python3 scripts/compare.py
python3 scripts/replay.py
```

* [Challenge](Challenge.lean) lists type contracts with no placeholders. It imports Quantitative17 for definitions and therefore also imports prior supporting theorems. [Solution](Solution.lean) applies the actual proof declarations. This is an open statement check. It is not a blind Lean Comparator challenge.
* [audit.py](scripts/audit.py) validates recorded sources and objects and the project graph. It rejects explicit unsafe or placeholder constructs in project proof sources. It prints readable statements, actual definitions and fully elaborated types with pp.all, pp.deepTerms and pp.proofs. A second Lean process imports Solution without loading extensions and recomputes axiom dependencies with Lean.collectAxioms. Both inventories must agree for every declaration in [verification.json](verification.json). The only accepted names are propext, Classical.choice and Quot.sound.
* The pinned leanchecker independently replays the new declarations of every selected module from its imports. Each run must identify the requested module and exit successfully. The supplementary [replay.py](scripts/replay.py) extends this to all local modules. Use `python3 scripts/audit.py --all` instead of a principal-only audit plus a separate replay for a single pass over all modules. Do not run two builds in the same output directory.
* [compare.py](scripts/compare.py) compares the fresh results with the frozen signatures, definitions, environment version, policy and transitive axiom sets. The large signatures are stored as [a gzip file](audit/elaborated.txt.gz). For example, `gzip -dc audit/elaborated.txt.gz | less` reads them without modifying the copy.
* The trust base includes the pinned toolchain, Lean kernel, loaded imports and the integrity of the machine. This is Lean's own replay checker. No independent implementation of the kernel is claimed. Neither the independent imports nor signature comparison can certify the mathematical reading of the manuscript.

The author may optionally run `python3 scripts/check_manuscript.py /path/to/main.tex`. Only the expected digests are included. All generated local evidence remains under .audit. External sources, compiled objects, caches and working logs should stay outside any public source archive.
