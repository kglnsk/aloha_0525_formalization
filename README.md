# Upper Bound 21/40 on the Capacity of Slotted ALOHA in Lean 4

[Русская версия](README.ru.md) · [Proof Map](docs/proof.md) · [Audit](audit/Audit.lean)

A self-contained **Lean 4** formalization proving that the capacity of the classical synchronous random multiple-access (slotted ALOHA) channel with ternary feedback is at most

$$
\frac{21}{40} = 0.525 \quad \text{packets per slot.}
$$

For the classical infinite-population Poisson model, this improves on the longstanding upper bound of $0.5683$ (Tsybakov and Likhanov, 1987) by $0.0433$ packets per slot.

Every part of the argument is checked directly by the Lean kernel: the combinatorial and probabilistic core, the entire numerical certificate (in exact rational arithmetic and the Bernstein basis, with no external solver or `native_decide`), private and shared randomization, and the full reduction from finite-interval clearing to arbitrary stopping times, the half-line, and causal online stability.

---

## The Problem and Main Result

An infinite population of stations shares a single synchronous slotted collision channel. Packets arrive according to a fresh homogeneous Poisson process (one packet per station). In each slot, every undelivered packet either transmits or stays silent; at the end of the slot, all stations receive immediate, error-free **ternary feedback**:

- **idle** (0 transmissions),
- **success** (1 transmission — the packet is delivered and leaves the system), or
- **collision** (2 or more transmissions — all colliding packets stay in the system).

The channel reveals only the ternary outcome, not the exact arrival time of a delivered packet, and there is no capture effect or multipacket reception. Beyond that, protocols are essentially unrestricted: in each slot they may enable arbitrary measurable sets of arrival times and private marks, may overlap and recombine past collisions freely, and may use the full ternary history, shared randomness, independent adaptive per-packet randomness, and (except in the causal-stability corollary) even non-causal look-ahead.

The central theorem bounds every stopping rule $T$ driven by public feedback and shared randomness on a fresh Poisson input (finite or on $[0, \infty)$), even when the protocol stops with packets still pending:

$$
40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T],
$$

where $D_T$ is the number of packets delivered by time $T$ (proved in extended nonnegative reals, so no integrability assumption is needed). Two classical formulations follow immediately:

- **Certified scanning capacity.** For unit-rate Poisson input on $[0, \infty)$, let $\tau_f(A)$ be the first slot by which the unexamined part of $[0, A]$ has measure zero (where $f$ may query outside $[0, A]$). Taking the supremum over all measurable strategies $f$ and all choices of shared and private probability spaces gives
  $$
  R = \sup_f \limsup_{A \to \infty} \frac{A}{\mathbb{E}[\tau_f(A)]} \le \frac{21}{40}.
  $$
- **Causal online throughput.** Starting from an empty system at arrival rate $\lambda$, if the fraction of undelivered packets $(N_t - D_t)/t$ vanishes in probability as $t \to \infty$, then $\lambda \le 21/40$. If a protocol discards packets at mean rate $\ell$ while keeping the physical queue sublinear in expectation, the delivered rate satisfies $\lambda - \ell \le 21/40$.

---

## How the Proof Works

The repository combines a modular analytic proof with an exact, kernel-verified numerical certificate. A full diagram and module-by-module guide live in the [Proof Map](docs/proof.md).

1. **Information gain from constrained successes.** Like classical upper bounds, the proof starts from the two exact clearing identities on an interval of length $A$ — expected deliveries and expected cleared length both equal $A$ — paired with a change-of-measure (information) inequality. Because a successful slot never reveals the delivered packet's exact location, earlier collisions restrict the set of positions that remain consistent with the public history. Introducing an auxiliary second candidate governed by independent exponential clocks converts those restrictions into an extra information gain, proved via direct bit counting on completed histories.

2. **Pair geometry, potentials, and history exchanges.** Overlapping collisions create intricate correlations among unresolved packets. To capture them, the proof tracks active *ordered pairs* originating from multiplicity-2 collisions. By Mecke's formula, a pair's conditional support forms a rectangle carved out by earlier collisions, and a rational potential tracks its creation and shrinkage. Shared multiplicity-3 constraints among active pairs form a witness graph, controlled through two complementary operations: replacing one packet in a triple to fund cross-pair charges across histories, and deleting two packets to bound non-adjacent interactions.

3. **Single-slot reduction and kernel-checked certificate.** Merging the accounting balances, potential drops, and graph bounds reduces the problem on any finite measure space to inequalities depending only on the query measure $a$ and the constrained overlap $b \le a$. Simple analytic bounds close the small tail ($a \le 1/20000$) and the large tail ($a \ge 7$). On $[1/20000, 7]$, a rational witness table of 110 nodes with 22 columns each (linearly interpolated over 109 intervals) discharges all matrix, exponential/logarithm, and bivariate polynomial inequalities strictly inside Lean's kernel via `decide +kernel`, using bit-packed Bernstein polynomials and exact outward-rounded integer arithmetic.

4. **From finite clearing to general access.** Because the finite-clearing bound $40\,\mu(X) \le 21\,\mathbb{E}[\tau]$ is proved for an arbitrary finite measure space $(X, \mu)$, independent per-packet marks and completed measures plug in directly. To remove the requirement of clearing the entire interval, a finite-depth amplification argument pads and recycles leftover packets across independent copies — replacing a binomial-to-Poisson limit with explicit second-moment bounds — so any hypothetical advantage $40\,\mathbb{E}[D_T] - 21\,\mathbb{E}[T] > 0$ contradicts a rough binary-splitting cleanup bound. Finally, gluing unit-length Poisson strips builds the canonical half-line process, where ternary outcomes stabilize pathwise even for unbounded or infinite-measure queries, yielding the general stopping-time, scanning-rate, and causal-stability theorems.

---

## Project Layout

The project comprises **458 library modules** and **3 audit scripts** (**461 `.lean` files**, **40,788 lines of Lean**), pinned to Lean and Mathlib **v4.33.1**.

| Path | Contents |
| --- | --- |
| [`src/`](src) | 457 Lean modules covering the model, analytic proof, numerical certificate, and general-access extensions. Single root import: [`src/AlohaBound.lean`](src/AlohaBound.lean). |
| [`Witness/Binding.lean`](Witness/Binding.lean) | Reads `data/witness.json` at elaboration time and proves via the kernel that all $110 \times 22 = 2{,}420$ entries match [`src/Nodes.lean`](src/Nodes.lean). |
| [`data/witness.json`](data/witness.json) | Exact decimal witness table for the $21/40$ certificate. |
| [`audit/`](audit) | Automated verification scripts checking theorem types, axioms, and proof-term dependencies ([`Audit.lean`](audit/Audit.lean), [`AuditAnalytic.lean`](audit/AuditAnalytic.lean), [`AuditCertificate.lean`](audit/AuditCertificate.lean)). |
| [`docs/`](docs) | Detailed proof maps in English ([`proof.md`](docs/proof.md)) and Russian ([`proof.ru.md`](docs/proof.ru.md)). |
| [`check.sh`](check.sh) | Convenience script for full or partial verification. |

### Key Entry Points

All public theorems live in the namespace `Aloha.Reference` (except `Aloha.Certificate.full`).

| Statement | Declarations | File |
| --- | --- | --- |
| General stopping bound $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ (finite & half-line) | `Canonical.finite_stopping`, `Canonical.line_stopping` | [`src/CertifiedAccess.lean`](src/CertifiedAccess.lean) |
| Half-line scanning capacity $R \le 21/40 = 0.525$ | `Canonical.full_rate`, `Canonical.capacity_decimal` | [`src/CertifiedAccess.lean`](src/CertifiedAccess.lean), [`src/PrivateAccess.lean`](src/PrivateAccess.lean) |
| Causal online stability $\lambda \le 21/40$ | `Canonical.stable`, `Canonical.online` | [`src/PrivateAccess.lean`](src/PrivateAccess.lean), [`src/CanonicalHalfLine.lean`](src/CanonicalHalfLine.lean) |
| Finite clearing on $[0, A]$ and arbitrary finite measure spaces | `interval_randomized`, `independent_bound` | [`src/CertifiedInterval.lean`](src/CertifiedInterval.lean), [`src/CertifiedClearing.lean`](src/CertifiedClearing.lean) |
| Self-contained numerical certificate | `Certificate.full` | [`src/FullCertificate.lean`](src/FullCertificate.lean) |

Specialized corollaries — explicit two-stage Poisson marking, completed (Lebesgue) measures, conditional product laws for adaptive per-slot coin flips, constant-probability persistent ALOHA, and packet-loss accounting — are indexed in the [Proof Map](docs/proof.md#9-audited-top-level-theorems).

---

## Verification and Trust Base

With [elan](https://github.com/leanprover/elan) installed, run from the repository root:

```sh
lake exe cache get
sh check.sh
```

Without a POSIX shell, run `lake build` followed by `lake env lean -DwarningAsError=true audit/Audit.lean` after fetching the cache. (A cold build from source compiles all 458 modules with `-DwarningAsError=true` and typically takes on the order of 10–15 minutes once the Mathlib cache is unpacked.)

Partial checks are also available:

| Command | What it checks |
| --- | --- |
| `sh check.sh std` | 8 standalone combinatorial modules using only the Lean toolchain (no Mathlib) |
| `sh check.sh analytic` | Finite-clearing proof against the abstract [`Schedule`](src/Schedule.lean) interface, ensuring the numerical table is not imported |
| `sh check.sh certificate` | Witness synchronization (`Witness.Binding`) and proof of all numerical conditions |

### What You Need to Trust

Only the Lean 4.33.1 kernel, Mathlib v4.33.1, the three standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the formal definitions of the model (see [`Protocol.lean`](src/Protocol.lean), [`PublicStop.lean`](src/PublicStop.lean), [`CanonicalPoisson.lean`](src/CanonicalPoisson.lean), [`CanonicalHalfLine.lean`](src/CanonicalHalfLine.lean), and [`CertifiedAccess.lean`](src/CertifiedAccess.lean)).

- There are no `sorry`, custom `axiom`, `native_decide`, `unsafe`, `partial`, or compiler-override attributes anywhere in the codebase.
- [`audit/Audit.lean`](audit/Audit.lean) re-states the public theorem signatures explicitly (catching accidental extra hypotheses), rejects any unexpected transitive axiom across every `Aloha.*` declaration, and verifies that each of the 9 headline theorems genuinely depends on all 110 node checks, all 109 interval checks, both tails, and the core analytic lemmas.
- JSON parsing in [`Witness/Binding.lean`](Witness/Binding.lean) exists strictly to keep `data/witness.json` and [`src/Nodes.lean`](src/Nodes.lean) synchronized; the mathematical proof verifies the rational inequalities directly on `src/Nodes.lean` and does not trust the parser.
