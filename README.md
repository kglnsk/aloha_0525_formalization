# A 21/40 upper bound for slotted ALOHA in Lean 4

[Русское описание и карта доказательства](docs/proof.ru.md)

Consider a slotted collision channel with ternary feedback and a fresh Poisson input. Let $T$ be any integrable stopping time based on public feedback and independent shared randomness, and let $D_T$ count the packets delivered by $T$. This project proves

$$
40\,\mathbb E[D_T] \le 21\,\mathbb E[T].
$$

The result holds on a finite interval and on the positive half-line. The protocol may stop with packets still pending. Lean represents the upper bound as the exact rational $21/40=0.525$.

## Verify

With [elan](https://github.com/leanprover/elan) installed, run these commands from the project root.

```sh
lake exe cache get
sh check.sh
```

The project pins Lean and Mathlib to v4.33.1. The full command builds the proofs, checks the numerical witness and runs the [audit](audit/Audit.lean). A successful run exits with status zero. The audit checks theorem signatures, rejects unexpected transitive axioms and reports certificate dependencies for each main bound.

Without a POSIX shell, run `lake build` followed by `lake env lean -DwarningAsError=true audit/Audit.lean` after fetching the cache.

## Model

- In each slot, an undelivered packet decides whether to transmit. The public reply is idle, success or collision. Exactly one transmission delivers a packet. A success does not reveal the packet's position.
- A query is a measurable set of positions and private marks, determined by the public word and a shared seed. The seed is independent of the input. Packet marks are independent draws from an arbitrary probability law.
- A private mark can be an infinite sequence of independent uniform draws. An adaptive decision can use the slot index, arrival time, public replies, shared seed and the packet's own earlier decisions. The next attempts of active packets have the corresponding product law conditional on their recorded histories.
- A public stopping rule can depend on the shared seed. A run that never stops has infinite duration. The main inequalities also hold for extended nonnegative expectations.

## Results

All names below are in `Aloha.Reference`. Import [AlohaBound](src/AlohaBound.lean) for the full development.

| Result | Lean declarations |
| --- | --- |
| First public stopping time on a finite input or on the half-line | [Canonical.finite_stopping, Canonical.line_stopping](src/CertifiedAccess.lean) |
| Mean time to certify an interval of length $A$ at unit intensity is at least $40A/21$ | [interval_randomized, interval_rate](src/CertifiedInterval.lean) |
| Independent private marks and completed measures | [two_stage_bound](src/PrivateRandom.lean), [Canonical.two_stage_mean, completed_product](src/PrivateAccess.lean) |
| Conditional joint law of adaptive decisions | [Adaptive.next_attempts](src/RealizedCoins.lean), [Adaptive.online_attempts](src/OnlineCoins.lean) |
| Certified scanning rate on the half-line, including queries outside the target | [HalfLine.rate_bound](src/HalfLineRate.lean), [Canonical.full_rate](src/CertifiedAccess.lean) |
| Causal offered load from an empty system | [Canonical.stable](src/PrivateAccess.lean), [Canonical.online](src/CanonicalHalfLine.lean), [Adaptive.persistent_bound](src/OnlineAloha.lean) |
| Constant transmission probability for each active packet | [Adaptive.persistent_query, Adaptive.persistent_bound](src/OnlineAloha.lean) |
| Expected shortfall and packet losses | [HalfLine.shortfall, HalfLine.loss_rate](src/CausalMean.lean) |

Let $\tau_f(A)$ be the first time the unexamined part of the target interval has measure zero. The supremum covers measurable strategies and their choices of shared and private probability laws. The half-line result is

$$
R=\sup_f \limsup_{A\to\infty} \frac{A}{\mathbb E[\tau_f(A)]}\le \frac{21}{40}.
$$

For causal access at arrival rate $\lambda$, let $N_t$ count arrivals and set $Q_t=N_t-D_t$. The bound $\lambda\le21/40$ follows if $Q_t/t$ tends to zero in probability. **Discarded packets count as undelivered.** If the physical queue has sublinear expected size and the mean loss rate tends to $\ell$, the conclusion is $\lambda-\ell\le21/40$.

## Numerical verification

[Witness/Binding.lean](Witness/Binding.lean) reads [data/witness.json](data/witness.json) during elaboration. The kernel checks equality of the 2,420 rational entries with [the Lean table](src/Nodes.lean). The mathematical proof checks 110 nodes, 109 intervals and both tails. It uses exact arithmetic, polynomial bounds in the Bernstein basis and certified bounds for logarithms and exponentials.

[FullCertificate.lean](src/FullCertificate.lean) proves validity of the witness. [VerifiedSchedule.lean](src/VerifiedSchedule.lean) instantiates the parameters of the analytic proof. The public theorems require no certificate hypothesis. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.

## Focused checks

| Command | Scope |
| --- | --- |
| `sh check.sh analytic` | Finite clearing argument with the numerical conditions as hypotheses |
| `sh check.sh certificate` | Exact witness binding and proof of the numerical conditions |
| `sh check.sh std` | Eight combinatorial modules using only the Lean toolchain |

To inspect the main statements after a build, save this snippet as `Inspect.lean` and run `lake env lean Inspect.lean`.

```lean
import AlohaBound

open Aloha.Reference

#check Canonical.line_stopping
#check Canonical.full_rate
#check Canonical.stable
#print axioms Canonical.full_rate
```
