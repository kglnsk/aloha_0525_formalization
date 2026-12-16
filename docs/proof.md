# Proof Map

[README](../README.md) · [Русская версия](proof.ru.md) · [Root import](../src/AlohaBound.lean) · [Audit](../audit/Audit.lean)

This document maps the full **Lean 4** proof of the $21/40 = 0.525$ upper bound for slotted ALOHA (**458 library modules** and **3 audit files**, **40,788 lines**). The development splits cleanly at the abstract [`Schedule`](../src/Schedule.lean) interface: an **analytic proof** of the finite-clearing bound on arbitrary finite measure spaces, a **kernel-verified numerical certificate** discharging `Schedule`, and a **general-access extension** removing the finite-clearing restriction and adding private randomization, canonical probability spaces, the half-line, and causal stability.

---

## Architecture Overview

```mermaid
flowchart TD
    subgraph CORE["Analytic Core — sh check.sh analytic"]
        P1["1. Poisson Integration & Policy Trees\nPositionLaw · Protocol · Rendering · Stopping"]
        P2["2. Two-Candidate Information Bound\nTerminalGain · ChoiceBits · Information"]
        P3["3. Pair Geometry & Witness Graph\nRectangle · Shape · WitnessGraph · Quadratic"]
        P4["4. Exchanges & Double Deletion\nSwitch · ExchangeFunding · Deletion · TwoClasses · TriangleCost"]
        P5["5. Single-Slot Mecke & Path Ledger\nWindowBound · WordExchange · Compensated · PathBound · FiniteEstimate"]
        P1 --> P2
        P3 --> P4
        P4 --> P5
        P2 --> P5
        P1 --> P5
    end

    subgraph CERT["Numerical Certificate — sh check.sh certificate"]
        W["data/witness.json ↔ Witness/Binding\nNodes (110 × 22 rational table)"]
        R["Node Matrix Checks\nRows00–Rows10 · CheckedRows · CertifiedPrices"]
        L["Exp / Log & Chord Curvature\nExponentialProof · Logs0–Logs4 · NormalPanels · Gain"]
        B["Packed Bernstein Polynomials\nPacked · BernProgramProof · Tests00–Tests10 · Interior"]
        T["Small & Large Tails\nSmallTail (a ≤ 1/20000) · LargeTail (a ≥ 7)"]
        FC["FullCertificate → VerifiedSchedule"]
        W --> R --> FC
        W --> L --> FC
        W --> B --> FC
        T --> FC
    end

    SCH["Schedule (abstract interface)"]
    P5 --> SCH
    FC --> SCH
    SCH --> CC["CertifiedClearing & CertifiedInterval\n40 μ(X) ≤ 21 E[τ]"]

    subgraph EXT["General Access & Probability Spaces"]
        PR["7. Private Marks & Adaptive Coins\nOrderedSample · PrivateRandom · AdaptiveRandom · RealizedCoins"]
        ST["8.1 Arbitrary Stopping (Amplification)\nBinaryCleanup · RoughBound · ResidualMix · RepeatStage · StoppedBound"]
        HL["8.2 Canonical Poisson & Half-Line\nCanonicalPoisson · StripProcess · InfiniteScript · UnionBound · HalfLineRate"]
        CS["8.3 Causal Stability & Losses\nCausalInput · CausalMean · CausalProbability · OnlineAloha"]
        PR --> HL
        ST --> HL
        HL --> CS
    end

    CC --> PR
    CC --> ST
    P5 -. "FiniteEstimate" .-> ST
    HL --> END["CertifiedAccess & PrivateAccess\nfinite_stopping · line_stopping · full_rate · stable · online"]
    CS --> END
    END --> AUD["audit/Audit.lean\n9 audited theorems · standard axioms only"]
```

### Fast Reading Guide

To verify *what* the repository claims without reading all 461 files, inspect these files first:

1. [`src/Protocol.lean`](../src/Protocol.lean) and [`src/PublicStop.lean`](../src/PublicStop.lean) — channel replies, `Policy`, and public stopping rules `Stopped`.
2. [`src/PositionLaw.lean`](../src/PositionLaw.lean) and [`src/OrderedSample.lean`](../src/OrderedSample.lean) — Poisson expectation via iterated integrals and equivalence with two-stage marking.
3. [`src/CanonicalPoisson.lean`](../src/CanonicalPoisson.lean) and [`src/StripProcess.lean`](../src/StripProcess.lean) — explicit probability spaces for finite inputs and the half-line.
4. [`src/CertifiedInterval.lean`](../src/CertifiedInterval.lean), [`src/CertifiedAccess.lean`](../src/CertifiedAccess.lean), and [`src/PrivateAccess.lean`](../src/PrivateAccess.lean) — headline theorems (`interval_randomized`, `finite_stopping`, `line_stopping`, `full_rate`, `stable`).
5. [`audit/Audit.lean`](../audit/Audit.lean) — exact unpacked signatures, axiom sweep across `Aloha.*`, and proof-term dependency checks for all 9 top-level bounds.

---

## 1. Model, Poisson Integration, and Finite Clearing Setup

The core proof treats a protocol on an arbitrary measurable space $(X, \mathcal{F})$ equipped with a finite intensity measure $\mu$. A deterministic [`Policy`](../src/Protocol.lean) chooses a measurable set $Q(h) \subseteq X$ for every finite public history $h \in \{\mathrm{idle}, \mathrm{success}, \mathrm{collision}\}^*$ (stored newest reply first). Starting from the unexamined region $A = X$, each slot queries $S = A \cap Q(h)$ and counts the points of the packet multiset $x$ in $S$ (retaining multiplicities, so atomic measures are handled cleanly). On 0 or 1 packet, $S$ is removed from $A$; on 2 or more packets, $A$ is unchanged. The clearing time $\tau$ is the first slot at which $\mu(A) = 0$ (or $\infty$ if never reached).

Poisson expectations are defined in [`PositionLaw.lean`](../src/PositionLaw.lean) as $e^{-\mu(X)} \sum_{n=0}^{\infty} \frac{1}{n!} \int \cdots \int f(\{x_1, \dots, x_n\})\,d\mu(x_1)\cdots d\mu(x_n)$. At any finite horizon $n$, the finitely many reachable histories induce a finite measurable partition of $X$ by membership vectors; the protocol compiles to a finite ternary tree on that partition with exact equality of expectations. Shared randomization is added via a probability space $(\Omega, \nu)$ and joint measurability of $\{(s, x) : x \in Q_s(h)\}$.

| Role | Key modules |
| --- | --- |
| Discrete & continuous Poisson series | [`PoissonSeries`](../src/PoissonSeries.lean), [`PoissonOps`](../src/PoissonOps.lean), [`PoissonSplit`](../src/PoissonSplit.lean), [`PoissonDiagonal`](../src/PoissonDiagonal.lean), [`PoissonWindow`](../src/PoissonWindow.lean), [`PositionLaw`](../src/PositionLaw.lean) |
| Protocols and compilation to finite trees | [`Protocol`](../src/Protocol.lean), [`PathEval`](../src/PathEval.lean), [`FinitePolicy`](../src/FinitePolicy.lean), [`Rendering`](../src/Rendering.lean) |
| First hitting time, tails, and stopping-time reduction | [`FirstClearance`](../src/FirstClearance.lean) (`clearanceTime`, `survival_eq`), [`ExpectedTime`](../src/ExpectedTime.lean), [`Clearance`](../src/Clearance.lean), [`ScoreReduction`](../src/ScoreReduction.lean) (`FiniteEstimate`) |
| Shared randomness and specialization to $[0, A]$ | [`SeedVolume`](../src/SeedVolume.lean), [`SeedPolicy`](../src/SeedPolicy.lean) (`JointQueries`), [`SeedTime`](../src/SeedTime.lean), [`ExtendedBound`](../src/ExtendedBound.lean), [`RandomClearing`](../src/RandomClearing.lean), [`Clearing`](../src/Clearing.lean), [`IntervalClearing`](../src/IntervalClearing.lean) |

---

## 2. Two-Candidate Information Bound

Because a successful slot does not disclose the delivered packet's exact coordinate, the public word fixes disjoint success cells $B_j$ of length $a_j$, and past collision queries constrain where the single packet in each $B_j$ could sit. Let $b_j \le a_j$ be the measure of alternative positions inside $B_j$ preserving all prior collisions (given the remaining configuration), and let $c_j = a_j - b_j$.

To turn this restriction into a usable inequality, the proof compares the unit-rate Poisson law against a boosted reference measure of intensity $\lambda = 6.5$ that assigns ternary branch weights normalized by a three-branch factor $Z(a)$ (with log-weights $\ell_0(a), \ell_1(a)$ and $\ell_2 = 0$). In each success cell, a second independent uniform candidate is generated if an independent exponential clock of rate $a_j$ rings before a cutoff $\mathcal{T}(a_j)$ (giving probability $p(a_j) = 1 - e^{-a_j \mathcal{T}(a_j)}$). Revealing the binary choice between the two candidates in decreasing clock order via direct bit counting ([`ChoiceBits.lean`](../src/ChoiceBits.lean)) yields a gain on constrained successes, offset by a penalty $e(a_i)$ on long collisions.

Combining the resulting terminal-word inequality ([`TerminalGain.lean`](../src/TerminalGain.lean), [`Information.lean`](../src/Information.lean)) with the basic counting and cleared-length balances defines the per-slot base score. On any protocol with finite mean clearing time, $\mathbb{E}[n \cdot \mathbf{1}_{\{\tau > n\}}] = n\,\Pr(\tau > n) \to 0$ lets one lower-bound $A$ by the limit of any convergent upper bound on truncated-horizon scores ([`Stopping.lean`](../src/Stopping.lean)).

| Role | Key modules |
| --- | --- |
| Reference weights and tree sub-probability | [`ReferenceWeights`](../src/ReferenceWeights.lean), [`ReferenceCell`](../src/ReferenceCell.lean), [`Increasing`](../src/Increasing.lean), [`PublicWord`](../src/PublicWord.lean), [`PublicTree`](../src/PublicTree.lean) |
| Bit counting, discretized clocks, and label swapping | [`ChoiceBits`](../src/ChoiceBits.lean), [`Forced`](../src/Forced.lean), [`ClockLoss`](../src/ClockLoss.lean), [`ClockRace`](../src/ClockRace.lean), [`ClockTotal`](../src/ClockTotal.lean), [`RoundClocks`](../src/RoundClocks.lean), [`BinIntegral`](../src/BinIntegral.lean), [`Trial`](../src/Trial.lean), [`Qualification`](../src/Qualification.lean), [`TagCosts`](../src/TagCosts.lean), [`SwapLabels`](../src/SwapLabels.lean), [`EntropyMean`](../src/EntropyMean.lean), [`ForgetClock`](../src/ForgetClock.lean) |
| Terminal-cell and tree information inequality | [`TerminalCells`](../src/TerminalCells.lean), [`TerminalGain`](../src/TerminalGain.lean) (`terminalGain`), [`SuccessKernel`](../src/SuccessKernel.lean), [`Products`](../src/Products.lean), [`WordCells`](../src/WordCells.lean), [`Candidates`](../src/Candidates.lean), [`LeafReference`](../src/LeafReference.lean), [`LeafTrue`](../src/LeafTrue.lean), [`LeafScore`](../src/LeafScore.lean), [`Information`](../src/Information.lean) (`Tree.information`) |
| Base score, truncation, and exhaustion | [`ScorePath`](../src/ScorePath.lean), [`TrueTree`](../src/TrueTree.lean), [`PoissonMean`](../src/PoissonMean.lean), [`TerminalTotals`](../src/TerminalTotals.lean), [`CountBias`](../src/CountBias.lean), [`Exhaustion`](../src/Exhaustion.lean), [`SlotScore`](../src/SlotScore.lean), [`Truncated`](../src/Truncated.lean), [`Stopping`](../src/Stopping.lean) |

---

## 3. Pair Geometry, Potential, and Witness Graph

A packet is *free* if removing it leaves all past collisions satisfied (equivalently, it has not yet joined a multiplicity-2 collision, or *pair*). Whenever a free packet $x$ meets a partner $z$ in a pair, the proof activates the ordered pair $(x, z)$ — and both orientations if $z$ is also free — tracking it until either packet is delivered or enters a pair with a new partner.

Holding the rest of the configuration fixed, [`Rectangle.lean`](../src/Rectangle.lean) proves that the feasible coordinates for an active ordered pair form a Cartesian rectangle $\mathcal{R}_i \times \mathcal{S}_i$ carved out by past collision queries, and that the reverse orientation is active precisely when $x \in \mathcal{S}_i$. A rational potential $Q(r, \ell) = r^2 \Phi(\ell / r)$ charges the creation and shrinkage of active pairs (plus a survivor potential when one partner is delivered). Multiple active pairs competing over shared old collisions form a finite witness graph whose edges are indexed by multiplicity-3 collisions (*triples*); quadratic matrix inequalities aggregate the positive vertex charges across the whole graph.

| Role | Key modules |
| --- | --- |
| Rectangle support criterion | [`Rectangle`](../src/Rectangle.lean) (`rectangle`, `reverseOrder`) |
| Rational shape function $\Phi$, pair values, and discounts | [`Shape`](../src/Shape.lean), [`PairValue`](../src/PairValue.lean), [`Discounts`](../src/Discounts.lean), [`Overlap`](../src/Overlap.lean), [`Local`](../src/Local.lean), [`Special`](../src/Special.lean) |
| Witness graph and quadratic aggregation | [`WitnessGraph`](../src/WitnessGraph.lean), [`Quadratic`](../src/Quadratic.lean) (`quadratic`) |

---

## 4. Exchange Funding and Double Deletion

The two core combinatorial mechanisms bound the terms emitted by the witness graph, without touching continuous probability:

- **History exchanges (adjacent vertices).** Given a directed edge between two active pairs witnessed by a triple, the proof replaces a member of the source pair with a freshly inserted coordinate from $\mathcal{S}_i$, preserving every past public reply and delivery identity. To avoid overcounting across all reverse preimages sharing a split, costs are accounted in exact integer units of $J / 300$ (with $\varphi = 77/100$), distinguishing how each triple closes and maintaining a per-packet *reserve* (supremum of prior offers).
- **Double deletion (non-adjacent vertices).** Deleting the first participants of two non-adjacent active pairs leaves two distinct partners without creating an empty external residual; missed old collision groups satisfy deterministic containment envelopes that feed directly into the multi-point volume inequalities for 2, 3, 4, and 5 points inside the next query.

The first 8 modules below (`Rectangle`, `Switch`, `Deletion`, `History`, `Requests`, `Reroute`, `Coincidence`, `Allowance`) use only the Lean standard library and are checked independently by `sh check.sh std`.

| Role | Key modules |
| --- | --- |
| Full histories and point-replacement assignments | [`History`](../src/History.lean), [`Switch`](../src/Switch.lean), [`Requests`](../src/Requests.lean), [`Reroute`](../src/Reroute.lean), [`Coincidence`](../src/Coincidence.lean), [`Allowance`](../src/Allowance.lean) |
| Charge table, reserves, and global path funding | [`Counting`](../src/Counting.lean), [`ClosedCost`](../src/ClosedCost.lean), [`Table`](../src/Table.lean) (`chargeTable`), [`Events`](../src/Events.lean), [`Survivor`](../src/Survivor.lean), [`Offers`](../src/Offers.lean), [`Rates`](../src/Rates.lean), [`Reserve`](../src/Reserve.lean), [`Ledger`](../src/Ledger.lean), [`Funding`](../src/Funding.lean), [`Replacement`](../src/Replacement.lean), [`ExchangeFunding`](../src/ExchangeFunding.lean) (`exchangeFunding`) |
| Double deletion and multi-group volume bounds | [`Deletion`](../src/Deletion.lean) (`doubleDeletion`, `envelopes`), [`Extensions`](../src/Extensions.lean), [`OldCollision`](../src/OldCollision.lean), [`TwoClasses`](../src/TwoClasses.lean) (`twoGroup`), [`Triangles`](../src/Triangles.lean), [`TriangleMass`](../src/TriangleMass.lean), [`TriangleCost`](../src/TriangleCost.lean) (`triangleCost`) |

---

## 5. Single-Slot Mecke Integration and Path Accounting

This is the largest section of the repository. It lifts the abstract graph and combinatorial bounds to actual Poisson integrals along arbitrary protocol trees, working entirely with unnormalized prefix integrals (so one never divides by the probability of a public word, and null-measure cells are handled uniformly).

1. **Mecke calculus and the window estimate.** Applying one- and two-point Mecke formulas expresses expectations over active ordered pairs as rectangle integrals, and integrates over all possible interior configurations of the next query $B$ — free slots, slots constrained by an empty-exterior old collision, single-group constraints, two-group constraints (using exact 4- and 5-point volumes), and multi-group constraints (using the triangle-cost bound).
2. **Chronological tapes and transfers.** The chronological state tracks active pairs, survivors, partner counters, and reserves along a finite prefix. Tickets match every directed graph assignment to a reversed history via a shared integration measure (`WordExchange`), while separate integrals handle reserve refunds (`ReserveNet`) and double-deletion cross-terms (`CrossIntegral`).
3. **Global flow and the finite-horizon estimate.** Summing the compensated single-slot inequalities over all visited nodes of a tree of depth at most $n$ cancels telescoping potentials. On cleared leaves the remaining liability is nonpositive; on truncated leaves it is bounded linearly by $(\delta + 2k_* + \psi) n = \frac{39431}{100000} n$ ([`PathLeaves.lean`](../src/PathLeaves.lean)). Averaging over population sizes gives the central finite-tree theorem in [`FiniteEstimate.lean`](../src/FiniteEstimate.lean):
   $$
   \text{raw score}_n \le \frac{21}{40}\,\mathbb{E}[\min(\tau, n)] + \frac{39431}{100000}\,n\,\Pr(\tau > n),
   $$
   under the sole hypothesis `[Schedule]`.

| Role | Representative modules |
| --- | --- |
| Mecke formulas and rectangle laws | [`Mecke`](../src/Mecke.lean), [`MeckeIntegral`](../src/MeckeIntegral.lean), [`MeckeCompare`](../src/MeckeCompare.lean), [`Area`](../src/Area.lean), [`RectangleLaw`](../src/RectangleLaw.lean), [`PairBox`](../src/PairBox.lean), [`LocalLaw`](../src/LocalLaw.lean), [`Condition`](../src/Condition.lean), [`PrefixTable`](../src/PrefixTable.lean) |
| Single-window configuration integrals | [`Requirements`](../src/Requirements.lean), [`BirthMass`](../src/BirthMass.lean), [`FreeWindow`](../src/FreeWindow.lean), [`OldWindow`](../src/OldWindow.lean), [`HitIntegral`](../src/HitIntegral.lean), [`FirstCase`](../src/FirstCase.lean), [`TwoCases`](../src/TwoCases.lean), [`PastWindow`](../src/PastWindow.lean), [`WindowBound`](../src/WindowBound.lean) (`estimate`), [`WordWindow`](../src/WordWindow.lean), [`WindowRows`](../src/WindowRows.lean) |
| Chronological tapes, pair/survivor assets, and partner counts | [`Chronology`](../src/Chronology.lean), [`PublicTape`](../src/PublicTape.lean), [`ChronologicalOrders`](../src/ChronologicalOrders.lean), [`ChronologicalTable`](../src/ChronologicalTable.lean), [`PairBalance`](../src/PairBalance.lean), [`PartnerCharge`](../src/PartnerCharge.lean), [`PathFunding`](../src/PathFunding.lean), [`DeliveryTimes`](../src/DeliveryTimes.lean), [`SurvivorBalance`](../src/SurvivorBalance.lean), [`AssetBounds`](../src/AssetBounds.lean), [`SurvivorIntegral`](../src/SurvivorIntegral.lean), [`InsertCount`](../src/InsertCount.lean) |
| Exchange transfers, reserve debits, and cross-group integrals | [`SlotGraph`](../src/SlotGraph.lean), [`GraphCase`](../src/GraphCase.lean), [`ArrowTicket`](../src/ArrowTicket.lean), [`ActualTicket`](../src/ActualTicket.lean), [`InverseMass`](../src/InverseMass.lean), [`AllTickets`](../src/AllTickets.lean) (`Frame.path_funding`), [`LabelLaw`](../src/LabelLaw.lean), [`WordExchange`](../src/WordExchange.lean) (`Tape.exchange`), [`CloudLabels`](../src/CloudLabels.lean), [`Erasure`](../src/Erasure.lean), [`RefundIntegral`](../src/RefundIntegral.lean), [`ReserveNet`](../src/ReserveNet.lean), [`CrossIntegral`](../src/CrossIntegral.lean), [`CrossExpand`](../src/CrossExpand.lean), [`CrossPrivate`](../src/CrossPrivate.lean), [`InteriorTriple`](../src/InteriorTriple.lean) |
| Role-level caps and uniform supremum | [`Role`](../src/Role.lean), [`RoleTotals`](../src/RoleTotals.lean), [`SlotCost`](../src/SlotCost.lean), [`CorePrices`](../src/CorePrices.lean), [`JointCharges`](../src/JointCharges.lean), [`OneLineChoice`](../src/OneLineChoice.lean), [`WingCoverage`](../src/WingCoverage.lean), [`AwayTriple`](../src/AwayTriple.lean), [`UniformSup`](../src/UniformSup.lean), [`Account`](../src/Account.lean), [`CommonLine`](../src/CommonLine.lean), [`BasicCaps`](../src/BasicCaps.lean), [`TriangleCaps`](../src/TriangleCaps.lean), [`PastCaps`](../src/PastCaps.lean), [`BothCaps`](../src/BothCaps.lean), [`SlotCaps`](../src/SlotCaps.lean) |
| Compensated slot, tree flow, and finite-horizon estimate | [`IntegralGap`](../src/IntegralGap.lean), [`Compensated`](../src/Compensated.lean) (`compensated_integral`), [`RealSlot`](../src/RealSlot.lean), [`RealNull`](../src/RealNull.lean), [`VisitIntegral`](../src/VisitIntegral.lean), [`FlowTree`](../src/FlowTree.lean), [`PrefixBalance`](../src/PrefixBalance.lean), [`PrefixAssets`](../src/PrefixAssets.lean), [`PathState`](../src/PathState.lean), [`PathStep`](../src/PathStep.lean), [`PathLeaves`](../src/PathLeaves.lean), [`PathBound`](../src/PathBound.lean) (`Tree.path_bound`), [`Population`](../src/Population.lean), [`FiniteEstimate`](../src/FiniteEstimate.lean) (`finite_estimate`) |

---

## 6. Numerical Certificate (110 Nodes, 109 Intervals, and Tails)

The abstract class [`Schedule`](../src/Schedule.lean) asks for a profile of 21 real-valued parameters at each query length $a \ge 0$ satisfying exact log-weight bounds, the matrix positive-semidefiniteness inequalities across the entire witness-graph degree grid, and the scalar free-slot and constrained-slot tests for all $0 \le b \le a$.

- **Witness binding.** [`data/witness.json`](../data/witness.json) holds 110 nodes spanning $[1/20000, 7]$, each with 22 exact decimal entries (including all breakpoints of the piecewise functions). [`Witness/Binding.lean`](../Witness/Binding.lean) parses the JSON during elaboration and proves `exact_table` by `decide +kernel`, matching all 2,420 rational values against [`Nodes.lean`](../src/Nodes.lean).
- **Matrices.** `Rows00`–`Rows10` verify the node matrix conditions via `decide +kernel`; [`PriceBlend`](../src/PriceBlend.lean) and [`AllDegrees`](../src/AllDegrees.lean) propagate them across linear interpolation, all overlaps $0 \le w \le a$, and all graph degrees up to infinity.
- **Exponentials, logarithms, and chord errors.** [`ExponentialProof.lean`](../src/ExponentialProof.lean) certifies outward-rounded integer enclosures of $\exp$ (range reduction by 128, Taylor truncation below degree 26, and 7 squarings). `Logs0`–`Logs4` certify endpoint upper bounds on $\log Z$ by exponentiation; [`LogCurvature`](../src/LogCurvature.lean) and [`NormalizerChord`](../src/NormalizerChord.lean) bound the quadratic chord error between adjacent nodes using the variance of a random variable on $[0, 1]$.
- **Bivariate Bernstein polynomials.** Writing $t = (a - l)/(r - l)$ and $v = (a - b)/a$, the scalar inequalities become bivariate polynomials on $[0, 1]^2$. To verify them rapidly inside Lean's kernel without `native_decide`, coefficients in the unnormalized Bernstein basis are bit-packed into single large integers with radix $2^{1024}$ ([`BitDigits`](../src/BitDigits.lean), [`Packed`](../src/Packed.lean)), with non-overflow proved formally. `Tests00`–`Tests10` discharge all 109 intervals via `decide +kernel`, alongside exact de Casteljau subdivision where needed.
- **Tails and assembly.** [`SmallTail`](../src/SmallTail.lean) ($0 < a \le 1/20000$) and [`LargeTail`](../src/LargeTail.lean) ($a \ge 7$) use constant profiles (on the large tail, keeping just the $n = 4$ term of the subtracted series suffices). [`FullCertificate`](../src/FullCertificate.lean) assembles all pieces into `Certificate.full`, [`VerifiedSchedule`](../src/VerifiedSchedule.lean) supplies `Certificate.schedule : Schedule`, and [`CertifiedClearing`](../src/CertifiedClearing.lean) / [`CertifiedInterval`](../src/CertifiedInterval.lean) discharge `Schedule` permanently to yield $40\,\mu(X) \le 21\,\mathbb{E}[\tau]$.

| Role | Key modules |
| --- | --- |
| Witness table and JSON sync | [`data/witness.json`](../data/witness.json), [`Witness/Binding`](../Witness/Binding.lean), [`NodesBase`](../src/NodesBase.lean), [`Nodes`](../src/Nodes.lean), [`MeshData`](../src/MeshData.lean), [`RealMesh`](../src/RealMesh.lean) |
| Matrix inequalities | [`Matrices`](../src/Matrices.lean), [`NumericCast`](../src/NumericCast.lean), [`PriceLift`](../src/PriceLift.lean), [`PriceBlend`](../src/PriceBlend.lean), [`AllDegrees`](../src/AllDegrees.lean), `Rows00`–`Rows10`, [`CheckedRows`](../src/CheckedRows.lean), [`TailRows`](../src/TailRows.lean), [`CertifiedPrices`](../src/CertifiedPrices.lean), [`VertexPrices`](../src/VertexPrices.lean), [`GraphPrices`](../src/GraphPrices.lean) |
| Certified $\exp$, $\log Z$, and gain bounds | [`ExponentialData`](../src/ExponentialData.lean), [`ExponentialProof`](../src/ExponentialProof.lean), [`LogData`](../src/LogData.lean), [`LogTests`](../src/LogTests.lean), `Logs0`–`Logs4`, [`LogChecks`](../src/LogChecks.lean), [`LogConstants`](../src/LogConstants.lean), [`Normalizer`](../src/Normalizer.lean), [`ExpMoments`](../src/ExpMoments.lean), [`LogCurvature`](../src/LogCurvature.lean), [`QuadraticChord`](../src/QuadraticChord.lean), [`NormalizerTerms`](../src/NormalizerTerms.lean), [`NormalizerChord`](../src/NormalizerChord.lean), [`PanelData`](../src/PanelData.lean), [`ClockPanels`](../src/ClockPanels.lean), [`NormalPanels`](../src/NormalPanels.lean), [`Gain`](../src/Gain.lean), [`GainFormula`](../src/GainFormula.lean) |
| Bit-packed Bernstein checks & interior scalar tests | [`BitDigits`](../src/BitDigits.lean), [`Packed`](../src/Packed.lean), [`PackedMeaning`](../src/PackedMeaning.lean), [`PackedOps`](../src/PackedOps.lean), [`PackedDigits`](../src/PackedDigits.lean), [`Bernstein`](../src/Bernstein.lean), [`BernProgram`](../src/BernProgram.lean), [`BernProgramProof`](../src/BernProgramProof.lean), [`ScalarData`](../src/ScalarData.lean), `Tests00`–`Tests10`, [`AllPanels`](../src/AllPanels.lean), [`EndpointTests`](../src/EndpointTests.lean), [`PolynomialCertificate`](../src/PolynomialCertificate.lean), [`ScalarModel`](../src/ScalarModel.lean), [`ScalarEval`](../src/ScalarEval.lean), [`NormalCore`](../src/NormalCore.lean), [`PriceCriteria`](../src/PriceCriteria.lean), [`PanelChoice`](../src/PanelChoice.lean), [`PowerBounds`](../src/PowerBounds.lean), [`PointBounds`](../src/PointBounds.lean), [`StepBounds`](../src/StepBounds.lean), [`PricePanels`](../src/PricePanels.lean), [`ScalarSums`](../src/ScalarSums.lean), [`SeriesProof`](../src/SeriesProof.lean), [`BirthPanels`](../src/BirthPanels.lean), [`BirthCases`](../src/BirthCases.lean), [`FirstCases`](../src/FirstCases.lean), [`OtherCases`](../src/OtherCases.lean), [`Interior`](../src/Interior.lean) |
| Tails, assembly, and certified clearing | [`TailProfiles`](../src/TailProfiles.lean), [`TailPrices`](../src/TailPrices.lean), [`TailMixed`](../src/TailMixed.lean), [`SmallTail`](../src/SmallTail.lean), [`LargeTail`](../src/LargeTail.lean), [`Selection`](../src/Selection.lean), [`FullCertificate`](../src/FullCertificate.lean) (`full`), [`Schedule`](../src/Schedule.lean), [`VerifiedSchedule`](../src/VerifiedSchedule.lean) (`schedule`), [`Analytic`](../src/Analytic.lean), [`CertifiedWindow`](../src/CertifiedWindow.lean), [`CertifiedClearing`](../src/CertifiedClearing.lean) (`independent_bound`), [`CertifiedInterval`](../src/CertifiedInterval.lean) (`interval_randomized`) |

---

## 7. Private Randomness and Adaptive Decisions

Because `independent_bound` applies to any finite measure space, attaching an independent private mark with arbitrary probability law $\rho$ on $U$ replaces $[0, A]$ with $\mathbb{R} \times U$ under the product measure $dx\,\rho(du)$, preserving total mass $A$.

- **Two-stage marking equivalence.** [`OrderedSample.lean`](../src/OrderedSample.lean) applies Fubini's theorem at every fixed population size $n$, showing (`marked_level`) that integrating against $\mu \otimes \rho$ equals drawing the packet positions first and then attaching one independent mark per packet (even if two packets happen to share a coordinate). Completed measures — allowing all Lebesgue-measurable position sets or completed product sets — follow directly via `NullMeasurableSpace` in [`PrivateRandom`](../src/PrivateRandom.lean) and [`PrivateAccess`](../src/PrivateAccess.lean).
- **Adaptive per-slot coin flips.** Taking $U = \mathbb{N} \to \mathbb{R}$ with the infinite product law `coins` of independent $\mathrm{Uniform}[0, 1]$ coordinates, [`AdaptiveRandom`](../src/AdaptiveRandom.lean) defines protocols whose transmission probability $p \in [0, 1]$ may depend on the shared seed, arrival time, public word, and the packet's own prior transmission record. At step $k$, comparing $u_k < p$ uses a strictly fresh coordinate. [`RealizedCoins`](../src/RealizedCoins.lean) (`Adaptive.next_attempts`) and [`OnlineCoins`](../src/OnlineCoins.lean) (`Adaptive.online_attempts`) verify that, for any fixed arrival times and shared seed, the joint probability of observing a public word, active packet records, and a prescribed next-slot attempt pattern factors cleanly as $\Pr(E) \prod p_i \prod (1 - p_i)$, including when $\Pr(E) = 0$ or $p_i \in \{0, 1\}$.

| Role | Key modules |
| --- | --- |
| Product-measure marking, two-stage law, and completions | [`OrderedSample`](../src/OrderedSample.lean), [`MarkDraw`](../src/MarkDraw.lean), [`PrivateRandom`](../src/PrivateRandom.lean), [`PrivateAccess`](../src/PrivateAccess.lean) |
| Infinite i.i.d. coin tapes and adaptive protocols | [`FreshCoins`](../src/FreshCoins.lean), [`AdaptiveRandom`](../src/AdaptiveRandom.lean), [`TeamCoins`](../src/TeamCoins.lean), [`ActualHistory`](../src/ActualHistory.lean), [`RealizedCoins`](../src/RealizedCoins.lean), [`OnlineCoins`](../src/OnlineCoins.lean) |

---

## 8. From Finite Clearing to Arbitrary Stopping, the Half-Line, and Causal Stability

### 8.1 Arbitrary Stopping via Amplification

A [`Stopped`](../src/PublicStop.lean) protocol pairs a `Policy` with an arbitrary public halting predicate `halt : History → Prop` (which may depend on the shared seed and may stop on the empty history). To prove $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ without requiring the interval to be cleared, define the mean residual $r = A - \mathbb{E}[D_T]$ and the excess gain $G = 40\,\mathbb{E}[D_T] - 21\,\mathbb{E}[T]$ for any finite-horizon experiment (encoded as a finite tree `Script`).

1. **Rough bound.** Appending finite randomized binary splitting on fresh mark bits clears a residual of $k$ packets in at most $1 + 4k$ expected slots ([`BinaryCleanup`](../src/BinaryCleanup.lean)). Truncating cleanly via [`CleanupCut`](../src/CleanupCut.lean) and feeding the result into `FiniteEstimate` gives $40 A \le 21(\mathbb{E}[T] + 1 + 4r)$, i.e., $G \le 21 + 44r$ ([`RoughBound`](../src/RoughBound.lean), [`AccessBlock`](../src/AccessBlock.lean)).
2. **Quantitative amplification.** Suppose some finite block $P$ achieved $G > 0$. By padding its residual with fresh Poisson input up to an integer multiple of $P$'s mass, taking many independent replicas, and routing the leftover packets into virtual bins via fresh product marks (without needing binary-digit isomorphisms), one can re-run $P$ on the residuals. Because inserting one packet changes the total gain across all bins by at most $2D$, [`BinChange`](../src/BinChange.lean) and [`ResidualMix`](../src/ResidualMix.lean) compare the actual residual count against a Poisson variable of the same mean using only second moments (without assuming independence across bins).
3. **Contradiction.** Iterating this step $k$ times produces a block with residual at most $mA$ and gain at least $m k G / 2$ for some integer $m \ge 1$ ([`RepeatStage`](../src/RepeatStage.lean), [`StoppedBound`](../src/StoppedBound.lean)). For large $k$, this violates $m k G / 2 \le 21 + 44 m A$, forcing $G \le 0$ — including when $r = 0$.

### 8.2 Canonical Poisson Processes and the Half-Line

To avoid relying solely on an abstract expectation functional, [`CanonicalPoisson`](../src/CanonicalPoisson.lean) constructs an explicit probability measure `vectors μ` on $\Sigma_{n : \mathbb{N}} (\mathrm{Fin}\,n \to X)$ and verifies its Poisson law. [`StripProcess`](../src/StripProcess.lean) combines independent copies on unit intervals $(k, k+1]$ via `Measure.infinitePi`, and [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean) verifies exact compatibility of restrictions to every finite prefix $[0, a]$.

For any fixed query $S$ on the half-line — even unbounded or of infinite measure — the clipped count $\min(|S \cap x_i|, 2)$ along increasing prefixes $x_i$ is monotone and therefore stabilizes for sufficiently large $i$ ([`InfiniteScript`](../src/InfiniteScript.lean)). Dominated convergence in prefix length transfers $40\,\mathbb{E}[D_{\min(T, n)}] \le 21\,\mathbb{E}[\min(T, n)]$ to the half-line, and monotone convergence in $n$ removes the horizon ([`UnionBound`](../src/UnionBound.lean)), with [`PublicClock`](../src/PublicClock.lean) matching the limit to the first hitting time (`∞` if never stopped). Taking $T$ to be the first certified clearing time of $[0, A]$ gives $D_T \ge N([0, A])$ almost surely whenever $\mathbb{E}[T] < \infty$ ([`UnionClearance`](../src/UnionClearance.lean)), establishing $R \le 21/40$ ([`HalfLineRate`](../src/HalfLineRate.lean), [`CertifiedAccess`](../src/CertifiedAccess.lean)).

### 8.3 Causal Stability, Persistent ALOHA, and Packet Losses

For a causal protocol starting empty at arrival rate $\lambda \ge 0$ (where every query in slot $k+1$ stays inside $[0, \lambda(k+1)]$), set $Q_t = N_t - D_t$ to be the total number of undelivered packets at time $t$. Applying the stopping bound at the deterministic horizon $t$ yields $\mathbb{E}[Q_t] \ge (\lambda - 21/40)t$ ([`CausalMean`](../src/CausalMean.lean)). When $Q_t / t \to 0$ in probability, the exact second moment $\mathbb{E}[N_t^2] = (\lambda t)^2 + \lambda t$ forces $\mathbb{E}[Q_t]/t \to 0$ and hence $\lambda \le 21/40$ ([`CausalProbability`](../src/CausalProbability.lean)). If discarded packets leave a physical queue $B_t$ with cumulative losses $L_t$ ($Q_t = B_t + L_t$), sublinear $\mathbb{E}[B_t]$ and $\mathbb{E}[L_t]/t \to \ell$ imply $\lambda - \ell \le 21/40$. [`OnlineAloha`](../src/OnlineAloha.lean) packages arrival-gated adaptive protocols and constant-probability persistent ALOHA explicitly.

| Role | Key modules |
| --- | --- |
| Stopped scripts and public halting rules | [`AccessScript`](../src/AccessScript.lean), [`PullScript`](../src/PullScript.lean), [`PublicStop`](../src/PublicStop.lean), [`ScriptTree`](../src/ScriptTree.lean) |
| Binary cleanup, rough bound, and amplification | [`HalfCounts`](../src/HalfCounts.lean), [`BinaryCleanup`](../src/BinaryCleanup.lean), [`CleanupCut`](../src/CleanupCut.lean), [`RoughBound`](../src/RoughBound.lean), [`ReplicaLaw`](../src/ReplicaLaw.lean), [`AccessBlock`](../src/AccessBlock.lean), [`MarkedStage`](../src/MarkedStage.lean), [`ScriptBins`](../src/ScriptBins.lean), [`BinChange`](../src/BinChange.lean), [`ResidualMix`](../src/ResidualMix.lean), [`RepeatStage`](../src/RepeatStage.lean), [`StoppedBound`](../src/StoppedBound.lean), [`StoppedSeed`](../src/StoppedSeed.lean), [`StoppingLaw`](../src/StoppingLaw.lean), [`CertifiedStop`](../src/CertifiedStop.lean) |
| Canonical Poisson spaces & expectation identities | [`PacketSample`](../src/PacketSample.lean), [`IndependentPart`](../src/IndependentPart.lean), [`SampleOperations`](../src/SampleOperations.lean), [`SampleCount`](../src/SampleCount.lean), [`CountMoments`](../src/CountMoments.lean), [`CanonicalPoisson`](../src/CanonicalPoisson.lean), [`FreshCoordinate`](../src/FreshCoordinate.lean), [`ClearingIdentity`](../src/ClearingIdentity.lean), [`SampleIdentity`](../src/SampleIdentity.lean) |
| Half-line stabilization, hitting times, and rate | [`JointRun`](../src/JointRun.lean), [`InfiniteScript`](../src/InfiniteScript.lean), [`UnionBound`](../src/UnionBound.lean), [`UnionClearance`](../src/UnionClearance.lean), [`HalfLineRate`](../src/HalfLineRate.lean), [`StripProcess`](../src/StripProcess.lean), [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean), [`PublicClock`](../src/PublicClock.lean), [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| Causal access, losses, and persistent ALOHA | [`CausalInput`](../src/CausalInput.lean), [`CausalMean`](../src/CausalMean.lean), [`CausalProbability`](../src/CausalProbability.lean), [`CausalHistory`](../src/CausalHistory.lean), [`OnlineAloha`](../src/OnlineAloha.lean) |

---

## 9. Audited Top-Level Theorems

The full audit script [`audit/Audit.lean`](../audit/Audit.lean) checks that every declaration in `Aloha.*` depends solely on `propext`, `Classical.choice`, and `Quot.sound`, verifies explicit unpacked signatures (preventing hidden extra assumptions), and traverses the proof terms of all 9 theorems below to confirm each one reaches `Certificate.full`, all 110 node checks (`valid000`–`valid109`), all 109 panel checks (`panel000`–`panel108`), `Tail.small`, `Tail.large`, and the analytic path bound.

| # | Declaration (`Aloha.Reference.*`) | What it establishes | Module |
| --- | --- | --- | --- |
| 1 | `interval_rate` | $A / \mathbb{E}[\tau] \le 0.525$ for finite clearing on $[0, A]$ with shared randomness | [`CertifiedInterval`](../src/CertifiedInterval.lean) |
| 2 | `two_stage_bound` | $40 A \le 21 \mathbb{E}[\tau]$ with explicit two-stage Poisson marking (`markLevel`) | [`PrivateRandom`](../src/PrivateRandom.lean) |
| 3 | `Canonical.finite_stopping` | $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ on any finite measure space (`vectors μ`) | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 4 | `Canonical.line_stopping` | $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ on the half-line (`stream ρ`) | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 5 | `Canonical.full_rate` | $R \le 21/40$ over all strategies and all shared/private probability laws | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 6 | `Canonical.stable` | $\lambda \le 21/40$ for causal access when $Q_t / t \to 0$ in probability | [`PrivateAccess`](../src/PrivateAccess.lean) |
| 7 | `Canonical.online` | Same stability bound for arrival-gated `Adaptive` coin-flip protocols | [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean) |
| 8 | `Adaptive.persistent_bound` | Same stability bound for constant transmission probability $p \in [0, 1]$ | [`OnlineAloha`](../src/OnlineAloha.lean) |
| 9 | `HalfLine.loss_rate` | $\lambda - \ell \le 21/40$ when queue is sublinear and losses have mean rate $\ell$ | [`CausalMean`](../src/CausalMean.lean) |

Two additional scripts allow modular auditing: [`audit/AuditAnalytic.lean`](../audit/AuditAnalytic.lean) verifies the analytic finite-clearing core without importing the numerical witness table, and [`audit/AuditCertificate.lean`](../audit/AuditCertificate.lean) verifies the witness binding and numerical certificate without importing `finite_estimate`.
