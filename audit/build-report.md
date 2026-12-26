# Build and verification report

## December 19 interface revision

Four interfaces were compiled from their revised source using the pinned Lean environment. The 130 unchanged modules used the previously compiled objects. Source and object digests were matched against the build records. The Lean kernel checker replayed **all 134 modules** from imports with the four new objects, then the principal audit replayed the **21 target modules** separately. The Lake environment accepted Solution.lean. A second environment read and the printed axiom reports agreed on **69 declarations**. The readable types, expanded signatures and definitions match the December 16 freeze. Only propext, Classical.choice and Quot.sound occur across the targets.

[Recompiled modules and interface checks](interface-review.json) · [Build object records](build.json) · [All-module replay](all-replay.json) · [Principal audit](results.json)

The build records contain the most recent compilation of each module. Their times span two runs. All current replay records are from December 19. The peak RSS of the baseline is historical. No full re-elaboration of the 130 unchanged sources was performed on December 19. The 43,460 package cache hashes and 822 external source and object pairs were verified again. The upstream Git blob check was repeated using the complete relevant subtrees. The package requires no private artifacts. The historical byte-reproduction route and the portable route are distinguished in the [guide](../REPRODUCTION.md).

# December 16 baseline

**Historical measurements only.** The timings, notice checks and source rebuild below describe the preceding review. The four revised sources and all current replays are recorded above. One coherent environment, Lean 4.33.1 on x86-64 Linux. See [the reproduction commands](../REPRODUCTION.md) and the [machine-readable measurements](measurements.json).

## Evidence

| Check | Actual result |
|---|---|
| Manuscript comparison | File SHA-256 and all 59 indexed environment fingerprints match the frozen source |
| Lake | Native Lake loaded the TOML and manifest without changing the manifest. The final lake env lean -j1 Solution.lean check exited successfully |
| Upstream retrieval | Both local snapshot and direct upstream tar stream passed all 822 source hashes |
| Historical arithmetic imports | All 822 were recompiled from source without project objects. Each output matched the exact external object used for the project build |
| Project | 134 local modules compiled from source, including Challenge and Solution. No project object was seeded |
| Independent per-module replay | 134 local modules replayed from their imports. Each reported its target and exited successfully |
| Principal review | 21 modules replayed again. 69 named declarations checked with both printed axiom reports and a separate environment read |
| Trust | Only propext, Classical.choice and Quot.sound across the selected declarations. All source and object checks passed |
| Statement freeze | The expanded signatures and readable statements agree with the preliminary check in the historical environment. The comparison against the fresh output passed |

## How the run was isolated

A fresh directory received the project sources, pinned configuration, verified Git package checkouts and their caches. The search path was built from the local output directory and the nine declared Lake packages, plus the native toolchain's standard library. Only locked external arithmetic objects were seeded in the project output. The project build and independent arithmetic build ran concurrently. The latter started with an empty object tree and reused only the same declared Lake package cache. It rebuilt the exact dependency objects from source, then the release audit compared every byte hash between both trees. A third checkout independently exercised the HTTPS fetcher. These checks establish the source-to-object link for the arithmetic imports even though build order was overlapped.

The first source experiment compiled normally with project-relative paths. It produced a different digest for a module containing a source filename. A byte comparison located that path. Repeating the build with the historical input names in a read-only mount resolved the discrepancy. Only the complete locked run is used below. Four local ports received additional end-of-file attribution. They were recompiled in a separate output directory and all four objects matched the first pass byte for byte. [Both sets of hashes](notice-checks.json) are retained.

## Resources

The host exposed an Intel Core Ultra 5 225H, 14 logical CPUs, about 15.4 GiB of WSL memory and 4 GiB of swap. The project driver compiled serially with one Lean thread, a one-CPU quota and a 6 GiB cgroup memory limit. The arithmetic reconstruction used up to four one-thread jobs in a separate 7 GiB scope. Scopes shared mapped dependency pages. The highest recorded project child RSS was 7.92 GiB, including shared mappings. RSS is different from memory charged to a single cgroup.

| Work | Measured time |
|---|---|
| External source compilation with up to four jobs | Approximately 62.4 min elapsed, 194.0 min summed module times |
| Serial project compilation | 72.0 min summed module times for the December 16 sources |
| Earlier versions of the four notice-only files | 4.4 min extra, excluded above |
| Supplementary replay of all project modules | 9.5 min summed replay times |
| Final signature, axiom and principal replay pass | Approximately 10.9 min elapsed, including 1.3 min of principal module replay |

Times overlap. File sizes are logical sizes on disk, excluding duplicate review trees. Allow extra space and time for Git clones, caches, archive downloads, working files and swap.

| Component | Size |
|---|---|
| Native toolchain | 3.04 GiB |
| Lake packages with local build caches | 6.55 GiB |
| Selected arithmetic sources | 7.3 MiB |
| Project and arithmetic build output | 656.2 MiB |
| Raw project audit working directory | 95.5 MiB |

Plan for at least 20 GiB of free storage with warm caches and preferably more for initial downloads. The review run used the existing toolchain and recorded 43,460 package-cache files. [The cache fingerprint](lake-objects.json.gz) contains names and hashes only.

## Limits and records

Elan installation, cloning the nine Lake packages on an empty machine, obtaining fresh Mathlib caches from the network and the alternative uniform-flags serial route were not repeated. The tested result is a fresh project build with pinned package caches and a separate full reconstruction of the arithmetic dependencies. No timing or success guarantee is made for an uncached host. The scripts and lock files declare all required inputs. No credentials, private local path, other Lean version or paid service is required.

[Project records](build.json) contain source SHA-256, object SHA-256 and elapsed seconds per module. [Arithmetic records](external.json) and [all-module replay records](all-replay.json) contain object SHA-256 and elapsed seconds. [Principal results](results.json) list the allowed axioms, measured replays and signature digest. The archive contains source, comparison data and reports only.
