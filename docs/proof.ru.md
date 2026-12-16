# Карта доказательства

[README](../README.ru.md) · [English version](proof.md) · [Корневой импорт](../src/AlohaBound.lean) · [Аудит](../audit/Audit.lean)

Этот документ описывает архитектуру всей формализации на **Lean 4** верхней границы $21/40 = 0{,}525$ для синхронного случайного доступа (**458 библиотечных модулей** и **3 файла аудита**, **40 788 строк**). Проект чётко разделён на уровне абстрактного интерфейса [`Schedule`](../src/Schedule.lean): **аналитическое доказательство** оценки конечной очистки на произвольном пространстве с конечной мерой, **численный сертификат**, целиком проверенный ядром Lean, и **расширение на общий доступ**, снимающее ограничение конечной очистки и добавляющее приватную рандомизацию, канонические вероятностные пространства, полуось и причинную устойчивость.

---

## Общая схема зависимостей

```mermaid
flowchart TD
    subgraph CORE["Аналитическое ядро — sh check.sh analytic"]
        P1["1. Пуассоновские интегралы и деревья протоколов\nPositionLaw · Protocol · Rendering · Stopping"]
        P2["2. Информационная оценка по двум кандидатам\nTerminalGain · ChoiceBits · Information"]
        P3["3. Геометрия пар и граф свидетелей\nRectangle · Shape · WitnessGraph · Quadratic"]
        P4["4. Переносы и двойное удаление\nSwitch · ExchangeFunding · Deletion · TwoClasses · TriangleCost"]
        P5["5. Формула Мекке и баланс траектории\nWindowBound · WordExchange · Compensated · PathBound · FiniteEstimate"]
        P1 --> P2
        P3 --> P4
        P4 --> P5
        P2 --> P5
        P1 --> P5
    end

    subgraph CERT["Численный сертификат — sh check.sh certificate"]
        W["data/witness.json ↔ Witness/Binding\nNodes (таблица 110 × 22)"]
        R["Матричные условия в узлах\nRows00–Rows10 · CheckedRows · CertifiedPrices"]
        L["Exp / Log и ошибка хорды\nExponentialProof · Logs0–Logs4 · NormalPanels · Gain"]
        B["Упакованные полиномы Бернштейна\nPacked · BernProgramProof · Tests00–Tests10 · Interior"]
        T["Малый и большой хвосты\nSmallTail (a ≤ 1/20000) · LargeTail (a ≥ 7)"]
        FC["FullCertificate → VerifiedSchedule"]
        W --> R --> FC
        W --> L --> FC
        W --> B --> FC
        T --> FC
    end

    SCH["Schedule (абстрактный интерфейс)"]
    P5 --> SCH
    FC --> SCH
    SCH --> CC["CertifiedClearing и CertifiedInterval\n40 μ(X) ≤ 21 E[τ]"]

    subgraph EXT["Общий доступ и вероятностные пространства"]
        PR["7. Личные метки и адаптивные монетки\nOrderedSample · PrivateRandom · AdaptiveRandom · RealizedCoins"]
        ST["8.1 Произвольная остановка (усиление)\nBinaryCleanup · RoughBound · ResidualMix · RepeatStage · StoppedBound"]
        HL["8.2 Канонический процесс и полуось\nCanonicalPoisson · StripProcess · InfiniteScript · UnionBound · HalfLineRate"]
        CS["8.3 Причинная устойчивость и потери\nCausalInput · CausalMean · CausalProbability · OnlineAloha"]
        PR --> HL
        ST --> HL
        HL --> CS
    end

    CC --> PR
    CC --> ST
    P5 -. "FiniteEstimate" .-> ST
    HL --> END["CertifiedAccess и PrivateAccess\nfinite_stopping · line_stopping · full_rate · stable · online"]
    CS --> END
    END --> AUD["audit/Audit.lean\n9 проверяемых теорем · только стандартные аксиомы"]
```

### С чего начать чтение

Чтобы проверить, *что именно* доказано, не просматривая все 461 файл, достаточно прочитать:

1. [`src/Protocol.lean`](../src/Protocol.lean) и [`src/PublicStop.lean`](../src/PublicStop.lean) — ответы канала, `Policy` и правила публичной остановки `Stopped`.
2. [`src/PositionLaw.lean`](../src/PositionLaw.lean) и [`src/OrderedSample.lean`](../src/OrderedSample.lean) — пуассоновское среднее через повторные интегралы и равенство с двухэтапной маркировкой.
3. [`src/CanonicalPoisson.lean`](../src/CanonicalPoisson.lean) и [`src/StripProcess.lean`](../src/StripProcess.lean) — явные вероятностные пространства для конечного входа и полуоси.
4. [`src/CertifiedInterval.lean`](../src/CertifiedInterval.lean), [`src/CertifiedAccess.lean`](../src/CertifiedAccess.lean) и [`src/PrivateAccess.lean`](../src/PrivateAccess.lean) — итоговые теоремы (`interval_randomized`, `finite_stopping`, `line_stopping`, `full_rate`, `stable`).
5. [`audit/Audit.lean`](../audit/Audit.lean) — явно выписанные сигнатуры, обход аксиом по всему `Aloha.*` и проверка зависимостей термов для всех 9 главных теорем.

---

## 1. Модель, пуассоновские интегралы и постановка конечной очистки

Базовое доказательство работает на произвольном измеримом пространстве $(X, \mathcal{F})$ с конечной мерой интенсивности $\mu$. Детерминированная стратегия [`Policy`](../src/Protocol.lean) сопоставляет каждому конечному публичному слову $h \in \{\mathrm{idle}, \mathrm{success}, \mathrm{collision}\}^*$ (записанному от последнего ответа к первому) измеримое множество $Q(h) \subseteq X$. Стартуя с непросмотренной области $A = X$, алгоритм в каждом окне запрашивает $S = A \cap Q(h)$ и считает число точек мультимножества пакетов $x$ в $S$ (с учётом кратностей, поэтому допускаются и меры с атомами). При 0 или 1 пакете множество $S$ исключается из $A$; при 2 и более область $A$ сохраняется. Время очистки $\tau$ — первый момент, когда $\mu(A) = 0$ (или $\infty$, если этого не происходит).

В [`PositionLaw.lean`](../src/PositionLaw.lean) пуассоновское среднее задано формулой $e^{-\mu(X)} \sum_{n=0}^{\infty} \frac{1}{n!} \int \cdots \int f(\{x_1, \dots, x_n\})\,d\mu(x_1)\cdots d\mu(x_n)$. На любом конечном горизонте $n$ достижимых историй конечно много, и они порождают конечное измеримое разбиение $X$ по векторам принадлежности; протокол точно сводится к конечному троичному дереву на этом разбиении с сохранением средних. Общая случайность вводится вероятностным пространством $(\Omega, \nu)$ и совместной измеримостью множеств $\{(s, x) : x \in Q_s(h)\}$.

| Роль | Основные модули |
| --- | --- |
| Дискретные и непрерывные пуассоновские ряды | [`PoissonSeries`](../src/PoissonSeries.lean), [`PoissonOps`](../src/PoissonOps.lean), [`PoissonSplit`](../src/PoissonSplit.lean), [`PoissonDiagonal`](../src/PoissonDiagonal.lean), [`PoissonWindow`](../src/PoissonWindow.lean), [`PositionLaw`](../src/PositionLaw.lean) |
| Протоколы и компиляция в конечные деревья | [`Protocol`](../src/Protocol.lean), [`PathEval`](../src/PathEval.lean), [`FinitePolicy`](../src/FinitePolicy.lean), [`Rendering`](../src/Rendering.lean) |
| Первое время очистки, хвосты и теорема об остановке | [`FirstClearance`](../src/FirstClearance.lean) (`clearanceTime`, `survival_eq`), [`ExpectedTime`](../src/ExpectedTime.lean), [`Clearance`](../src/Clearance.lean), [`ScoreReduction`](../src/ScoreReduction.lean) (`FiniteEstimate`) |
| Общая случайность и специализация на $[0, A]$ | [`SeedVolume`](../src/SeedVolume.lean), [`SeedPolicy`](../src/SeedPolicy.lean) (`JointQueries`), [`SeedTime`](../src/SeedTime.lean), [`ExtendedBound`](../src/ExtendedBound.lean), [`RandomClearing`](../src/RandomClearing.lean), [`Clearing`](../src/Clearing.lean), [`IntervalClearing`](../src/IntervalClearing.lean) |

---

## 2. Информационная оценка по двум кандидатам

Поскольку успешное окно не сообщает точную координату доставленного пакета, публичное слово фиксирует непересекающиеся ячейки успеха $B_j$ длины $a_j$, а прежние конфликты ограничивают, где именно внутри $B_j$ мог находиться единственный пакет. Пусть $b_j \le a_j$ — мера допустимых замен в $B_j$, сохраняющих все прежние конфликты (при фиксированной остальной конфигурации), и $c_j = a_j - b_j$.

Чтобы извлечь из этого информационный выигрыш, исходный пуассоновский закон сравнивается со вспомогательной опорной мерой повышенной интенсивности $\lambda = 6{,}5$, где ветвям назначаются веса с нормировкой $Z(a)$ из трёх выражений (логарифмические веса $\ell_0(a), \ell_1(a)$ и $\ell_2 = 0$). В каждой ячейке успеха добавляется второй независимый равномерный кандидат, если экспоненциальные часы интенсивности $a_j$ сработали до порога $\mathcal{T}(a_j)$ (вероятность $p(a_j) = 1 - e^{-a_j \mathcal{T}(a_j)}$). Раскрытие двоичного выбора между двумя кандидатами в порядке убывания показаний часов оценивается прямым подсчётом битов ([`ChoiceBits.lean`](../src/ChoiceBits.lean)) и даёт выигрыш на ограниченных успехах за вычетом поправки $e(a_i)$ на длинные конфликты.

Соединение итогового неравенства для завершённых слов ([`TerminalGain.lean`](../src/TerminalGain.lean), [`Information.lean`](../src/Information.lean)) с базовыми балансами числа успехов и очищенной длины задаёт базовый балл окна. При конечном среднем времени очистки величина $n\,\Pr(\tau > n) \to 0$, что позволяет оценить $A$ снизу пределом любой сходящейся мажоранты усечённых баллов ([`Stopping.lean`](../src/Stopping.lean)).

| Роль | Основные модули |
| --- | --- |
| Опорные веса и субвероятность дерева | [`ReferenceWeights`](../src/ReferenceWeights.lean), [`ReferenceCell`](../src/ReferenceCell.lean), [`Increasing`](../src/Increasing.lean), [`PublicWord`](../src/PublicWord.lean), [`PublicTree`](../src/PublicTree.lean) |
| Подсчёт битов, дискретизация часов и перестановка меток | [`ChoiceBits`](../src/ChoiceBits.lean), [`Forced`](../src/Forced.lean), [`ClockLoss`](../src/ClockLoss.lean), [`ClockRace`](../src/ClockRace.lean), [`ClockTotal`](../src/ClockTotal.lean), [`RoundClocks`](../src/RoundClocks.lean), [`BinIntegral`](../src/BinIntegral.lean), [`Trial`](../src/Trial.lean), [`Qualification`](../src/Qualification.lean), [`TagCosts`](../src/TagCosts.lean), [`SwapLabels`](../src/SwapLabels.lean), [`EntropyMean`](../src/EntropyMean.lean), [`ForgetClock`](../src/ForgetClock.lean) |
| Неравенство на ячейках и дереве | [`TerminalCells`](../src/TerminalCells.lean), [`TerminalGain`](../src/TerminalGain.lean) (`terminalGain`), [`SuccessKernel`](../src/SuccessKernel.lean), [`Products`](../src/Products.lean), [`WordCells`](../src/WordCells.lean), [`Candidates`](../src/Candidates.lean), [`LeafReference`](../src/LeafReference.lean), [`LeafTrue`](../src/LeafTrue.lean), [`LeafScore`](../src/LeafScore.lean), [`Information`](../src/Information.lean) (`Tree.information`) |
| Базовый балл, усечение и исчерпание | [`ScorePath`](../src/ScorePath.lean), [`TrueTree`](../src/TrueTree.lean), [`PoissonMean`](../src/PoissonMean.lean), [`TerminalTotals`](../src/TerminalTotals.lean), [`CountBias`](../src/CountBias.lean), [`Exhaustion`](../src/Exhaustion.lean), [`SlotScore`](../src/SlotScore.lean), [`Truncated`](../src/Truncated.lean), [`Stopping`](../src/Stopping.lean) |

---

## 3. Геометрия пар, потенциал и граф свидетелей

Пакет называется *свободным*, если его удаление не нарушает ни одного прежнего конфликта (иначе говоря, он ещё не попадал в конфликт кратности два — *пару*). Когда свободный пакет $x$ встречается с партнёром $z$ в паре, активируется упорядоченная пара $(x, z)$ — а если свободны оба, то обе ориентации — и отслеживается до доставки любого из двух пакетов либо образования пары с новым партнёром.

При фиксации остальных точек [`Rectangle.lean`](../src/Rectangle.lean) доказывает, что допустимые положения активного порядка образуют прямоугольник $\mathcal{R}_i \times \mathcal{S}_i$, вырезанный прежними конфликтными запросами, причём обратный порядок активен ровно при $x \in \mathcal{S}_i$. Рациональный потенциал $Q(r, \ell) = r^2 \Phi(\ell / r)$ учитывает рождение и сжатие активных пар (в паре с потенциалом выжившего пакета после доставки одного из участников). Общие конфликты кратности три (*тройки*), связывающие несколько активных пар, образуют конечный граф свидетелей; квадратичные матричные оценки собирают расходы по всем вершинам с положительной ценой.

| Роль | Основные модули |
| --- | --- |
| Прямоугольный носитель активного порядка | [`Rectangle`](../src/Rectangle.lean) (`rectangle`, `reverseOrder`) |
| Рациональная функция формы $\Phi$, цены пар и скидки | [`Shape`](../src/Shape.lean), [`PairValue`](../src/PairValue.lean), [`Discounts`](../src/Discounts.lean), [`Overlap`](../src/Overlap.lean), [`Local`](../src/Local.lean), [`Special`](../src/Special.lean) |
| Граф свидетелей и квадратичное суммирование | [`WitnessGraph`](../src/WitnessGraph.lean), [`Quadratic`](../src/Quadratic.lean) (`quadratic`) |

---

## 4. Переносы между историями и двойное удаление

Два комбинаторных механизма ограничивают слагаемые, возникающие из графа свидетелей, целиком на дискретном уровне:

- **Замена точки (смежные вершины).** Для направленного ребра между двумя активными парами со свидетелем-тройкой участник исходной пары заменяется координатой из $\mathcal{S}_i$ с сохранением всех прошлых публичных ответов и личности доставленных пакетов. Чтобы избежать повторного счёта прообразов с общим разделением, расходы считаются в точных целых единицах $J / 300$ (при $\varphi = 77/100$) с разбором способа закрытия каждой тройки и учётом *резерва* владельца (супремума накопленных предложений).
- **Двойное удаление (несмежные вершины).** Удаление первых участников двух несмежных активных пар оставляет двух различных партнёров без возникновения пустого внешнего остатка; пропущенные группы старых конфликтов удовлетворяют точным включениям, которые переходят в оценки объёмов для конфигураций из 2, 3, 4 и 5 точек в следующем запросе.

Первые 8 модулей (`Rectangle`, `Switch`, `Deletion`, `History`, `Requests`, `Reroute`, `Coincidence`, `Allowance`) опираются только на стандартную библиотеку Lean (без Mathlib) и проверяются отдельно командой `sh check.sh std`.

| Роль | Основные модули |
| --- | --- |
| Полные истории и назначения при замене точки | [`History`](../src/History.lean), [`Switch`](../src/Switch.lean), [`Requests`](../src/Requests.lean), [`Reroute`](../src/Reroute.lean), [`Coincidence`](../src/Coincidence.lean), [`Allowance`](../src/Allowance.lean) |
| Таблица ставок, резервы и общее финансирование траектории | [`Counting`](../src/Counting.lean), [`ClosedCost`](../src/ClosedCost.lean), [`Table`](../src/Table.lean) (`chargeTable`), [`Events`](../src/Events.lean), [`Survivor`](../src/Survivor.lean), [`Offers`](../src/Offers.lean), [`Rates`](../src/Rates.lean), [`Reserve`](../src/Reserve.lean), [`Ledger`](../src/Ledger.lean), [`Funding`](../src/Funding.lean), [`Replacement`](../src/Replacement.lean), [`ExchangeFunding`](../src/ExchangeFunding.lean) (`exchangeFunding`) |
| Двойное удаление и оценки объёмов | [`Deletion`](../src/Deletion.lean) (`doubleDeletion`, `envelopes`), [`Extensions`](../src/Extensions.lean), [`OldCollision`](../src/OldCollision.lean), [`TwoClasses`](../src/TwoClasses.lean) (`twoGroup`), [`Triangles`](../src/Triangles.lean), [`TriangleMass`](../src/TriangleMass.lean), [`TriangleCost`](../src/TriangleCost.lean) (`triangleCost`) |

---

## 5. Формула Мекке для одного окна и баланс траектории

Самая объёмная часть репозитория переносит графовые и комбинаторные оценки на реальные пуассоновские интегралы вдоль произвольного дерева протокола. Все вычисления ведутся с ненормированными интегралами по префиксам, поэтому делить на вероятность публичного слова не приходится, а ячейки нулевой меры обрабатываются автоматически.

1. **Формулы Мекке и оценка окна.** Одно- и двухточечная формулы Мекке переводят средние по активным порядкам в интегралы по прямоугольникам и оценивают все внутренние конфигурации следующего запроса $B$ — свободные, с пустым внешним остатком, с одной группой ограничений, с двумя группами (через точные 4- и 5-точечные объёмы) и с тремя и более группами (через оценку треугольников).
2. **Хронологическая лента и переносы.** Вдоль конечного префикса отслеживаются активные пары, выжившие точки, счётчик различных партнёров и резервы. Билеты сопоставляют каждое направленное назначение графа изменённой истории с общей мерой интегрирования (`WordExchange`), а отдельные интегралы ограничивают возвраты резервов (`ReserveNet`) и перекрёстные слагаемые двойного удаления (`CrossIntegral`).
3. **Глобальный поток и оценка на конечном горизонте.** Суммирование скомпенсированных оценок по всем посещённым узлам дерева глубины не выше $n$ сокращает телескопические разности потенциалов. На завершённых листьях остаток неположителен, а на усечённых ограничен величиной $(\delta + 2k_* + \psi) n = \frac{39431}{100000} n$ ([`PathLeaves.lean`](../src/PathLeaves.lean)). Усреднение по числу пакетов даёт основную конечную оценку в [`FiniteEstimate.lean`](../src/FiniteEstimate.lean):
   $$
   \text{суммарный балл}_n \le \frac{21}{40}\,\mathbb{E}[\min(\tau, n)] + \frac{39431}{100000}\,n\,\Pr(\tau > n),
   $$
   при единственном предположении `[Schedule]`.

| Роль | Характерные модули |
| --- | --- |
| Формулы Мекке и законы на прямоугольниках | [`Mecke`](../src/Mecke.lean), [`MeckeIntegral`](../src/MeckeIntegral.lean), [`MeckeCompare`](../src/MeckeCompare.lean), [`Area`](../src/Area.lean), [`RectangleLaw`](../src/RectangleLaw.lean), [`PairBox`](../src/PairBox.lean), [`LocalLaw`](../src/LocalLaw.lean), [`Condition`](../src/Condition.lean), [`PrefixTable`](../src/PrefixTable.lean) |
| Интеграл по конфигурациям одного окна | [`Requirements`](../src/Requirements.lean), [`BirthMass`](../src/BirthMass.lean), [`FreeWindow`](../src/FreeWindow.lean), [`OldWindow`](../src/OldWindow.lean), [`HitIntegral`](../src/HitIntegral.lean), [`FirstCase`](../src/FirstCase.lean), [`TwoCases`](../src/TwoCases.lean), [`PastWindow`](../src/PastWindow.lean), [`WindowBound`](../src/WindowBound.lean) (`estimate`), [`WordWindow`](../src/WordWindow.lean), [`WindowRows`](../src/WindowRows.lean) |
| Хронологические ленты, активы пар/выживших и партнёры | [`Chronology`](../src/Chronology.lean), [`PublicTape`](../src/PublicTape.lean), [`ChronologicalOrders`](../src/ChronologicalOrders.lean), [`ChronologicalTable`](../src/ChronologicalTable.lean), [`PairBalance`](../src/PairBalance.lean), [`PartnerCharge`](../src/PartnerCharge.lean), [`PathFunding`](../src/PathFunding.lean), [`DeliveryTimes`](../src/DeliveryTimes.lean), [`SurvivorBalance`](../src/SurvivorBalance.lean), [`AssetBounds`](../src/AssetBounds.lean), [`SurvivorIntegral`](../src/SurvivorIntegral.lean), [`InsertCount`](../src/InsertCount.lean) |
| Переносы, списания резервов и перекрёстные интегралы | [`SlotGraph`](../src/SlotGraph.lean), [`GraphCase`](../src/GraphCase.lean), [`ArrowTicket`](../src/ArrowTicket.lean), [`ActualTicket`](../src/ActualTicket.lean), [`InverseMass`](../src/InverseMass.lean), [`AllTickets`](../src/AllTickets.lean) (`Frame.path_funding`), [`LabelLaw`](../src/LabelLaw.lean), [`WordExchange`](../src/WordExchange.lean) (`Tape.exchange`), [`CloudLabels`](../src/CloudLabels.lean), [`Erasure`](../src/Erasure.lean), [`RefundIntegral`](../src/RefundIntegral.lean), [`ReserveNet`](../src/ReserveNet.lean), [`CrossIntegral`](../src/CrossIntegral.lean), [`CrossExpand`](../src/CrossExpand.lean), [`CrossPrivate`](../src/CrossPrivate.lean), [`InteriorTriple`](../src/InteriorTriple.lean) |
| Ролевые ограничения и супремум по нумерациям | [`Role`](../src/Role.lean), [`RoleTotals`](../src/RoleTotals.lean), [`SlotCost`](../src/SlotCost.lean), [`CorePrices`](../src/CorePrices.lean), [`JointCharges`](../src/JointCharges.lean), [`OneLineChoice`](../src/OneLineChoice.lean), [`WingCoverage`](../src/WingCoverage.lean), [`AwayTriple`](../src/AwayTriple.lean), [`UniformSup`](../src/UniformSup.lean), [`Account`](../src/Account.lean), [`CommonLine`](../src/CommonLine.lean), [`BasicCaps`](../src/BasicCaps.lean), [`TriangleCaps`](../src/TriangleCaps.lean), [`PastCaps`](../src/PastCaps.lean), [`BothCaps`](../src/BothCaps.lean), [`SlotCaps`](../src/SlotCaps.lean) |
| Скомпенсированное окно, поток и конечная оценка | [`IntegralGap`](../src/IntegralGap.lean), [`Compensated`](../src/Compensated.lean) (`compensated_integral`), [`RealSlot`](../src/RealSlot.lean), [`RealNull`](../src/RealNull.lean), [`VisitIntegral`](../src/VisitIntegral.lean), [`FlowTree`](../src/FlowTree.lean), [`PrefixBalance`](../src/PrefixBalance.lean), [`PrefixAssets`](../src/PrefixAssets.lean), [`PathState`](../src/PathState.lean), [`PathStep`](../src/PathStep.lean), [`PathLeaves`](../src/PathLeaves.lean), [`PathBound`](../src/PathBound.lean) (`Tree.path_bound`), [`Population`](../src/Population.lean), [`FiniteEstimate`](../src/FiniteEstimate.lean) (`finite_estimate`) |

---

## 6. Численный сертификат (110 узлов, 109 промежутков и хвосты)

Абстрактный класс [`Schedule`](../src/Schedule.lean) требует набор из 21 вещественного параметра для каждой длины запроса $a \ge 0$, удовлетворяющий ограничениям на логарифмические веса, условиям положительной полуопределённости матриц по всей сетке степеней графа свидетелей, а также скалярным тестам для свободного и ограниченного окон при всех $0 \le b \le a$.

- **Привязка свидетеля.** Файл [`data/witness.json`](../data/witness.json) содержит 110 узлов на отрезке $[1/20000, 7]$ по 22 точных десятичных числа (включая все точки смены формул). [`Witness/Binding.lean`](../Witness/Binding.lean) читает JSON при разборе исходника и доказывает `exact_table` командой `decide +kernel`, сверяя все 2 420 рациональных значений с [`Nodes.lean`](../src/Nodes.lean).
- **Матрицы.** Модули `Rows00`–`Rows10` проверяют матричные условия в узлах через `decide +kernel`; [`PriceBlend`](../src/PriceBlend.lean) и [`AllDegrees`](../src/AllDegrees.lean) переносят их на линейную интерполяцию, все перекрытия $0 \le w \le a$ и все степени до бесконечности.
- **Экспоненты, логарифмы и погрешность хорды.** [`ExponentialProof.lean`](../src/ExponentialProof.lean) доказывает целочисленные интервальные оценки $\exp$ с внешним округлением (деление аргумента на 128, ряд Тейлора до степени ниже 26 и 7 возведений в квадрат). `Logs0`–`Logs4` проверяют верхние границы $\log Z$ в узлах экспоненцированием; [`LogCurvature`](../src/LogCurvature.lean) и [`NormalizerChord`](../src/NormalizerChord.lean) оценивают квадратичную погрешность хорды между узлами через дисперсию на $[0, 1]$.
- **Полиномы Бернштейна.** В координатах $t = (a - l)/(r - l)$ и $v = (a - b)/a$ скалярные тесты сводятся к полиномам двух переменных на $[0, 1]^2$. Для быстрой проверки непосредственно в ядре без `native_decide` коэффициенты в ненормированном базисе Бернштейна упаковываются в одно большое целое по основанию $2^{1024}$ ([`BitDigits`](../src/BitDigits.lean), [`Packed`](../src/Packed.lean)) с формальным контролем отсутствия переносов. `Tests00`–`Tests10` закрывают все 109 промежутков через `decide +kernel` (при необходимости с делением по де Кастельжо).
- **Хвосты и сборка.** [`SmallTail`](../src/SmallTail.lean) ($0 < a \le 1/20000$) и [`LargeTail`](../src/LargeTail.lean) ($a \ge 7$) используют постоянные профили (на правом хвосте достаточно удержать лишь член $n = 4$ вычитаемых рядов). [`FullCertificate`](../src/FullCertificate.lean) объединяет всё в `Certificate.full`, [`VerifiedSchedule`](../src/VerifiedSchedule.lean) строит `Certificate.schedule : Schedule`, а [`CertifiedClearing`](../src/CertifiedClearing.lean) и [`CertifiedInterval`](../src/CertifiedInterval.lean) окончательно закрывают гипотезу `Schedule`, давая $40\,\mu(X) \le 21\,\mathbb{E}[\tau]$.

| Роль | Основные модули |
| --- | --- |
| Таблица и синхронизация с JSON | [`data/witness.json`](../data/witness.json), [`Witness/Binding`](../Witness/Binding.lean), [`NodesBase`](../src/NodesBase.lean), [`Nodes`](../src/Nodes.lean), [`MeshData`](../src/MeshData.lean), [`RealMesh`](../src/RealMesh.lean) |
| Матричные неравенства | [`Matrices`](../src/Matrices.lean), [`NumericCast`](../src/NumericCast.lean), [`PriceLift`](../src/PriceLift.lean), [`PriceBlend`](../src/PriceBlend.lean), [`AllDegrees`](../src/AllDegrees.lean), `Rows00`–`Rows10`, [`CheckedRows`](../src/CheckedRows.lean), [`TailRows`](../src/TailRows.lean), [`CertifiedPrices`](../src/CertifiedPrices.lean), [`VertexPrices`](../src/VertexPrices.lean), [`GraphPrices`](../src/GraphPrices.lean) |
| Сертифицированные $\exp$, $\log Z$ и выигрыш | [`ExponentialData`](../src/ExponentialData.lean), [`ExponentialProof`](../src/ExponentialProof.lean), [`LogData`](../src/LogData.lean), [`LogTests`](../src/LogTests.lean), `Logs0`–`Logs4`, [`LogChecks`](../src/LogChecks.lean), [`LogConstants`](../src/LogConstants.lean), [`Normalizer`](../src/Normalizer.lean), [`ExpMoments`](../src/ExpMoments.lean), [`LogCurvature`](../src/LogCurvature.lean), [`QuadraticChord`](../src/QuadraticChord.lean), [`NormalizerTerms`](../src/NormalizerTerms.lean), [`NormalizerChord`](../src/NormalizerChord.lean), [`PanelData`](../src/PanelData.lean), [`ClockPanels`](../src/ClockPanels.lean), [`NormalPanels`](../src/NormalPanels.lean), [`Gain`](../src/Gain.lean), [`GainFormula`](../src/GainFormula.lean) |
| Упакованные проверки Бернштейна и скалярные тесты | [`BitDigits`](../src/BitDigits.lean), [`Packed`](../src/Packed.lean), [`PackedMeaning`](../src/PackedMeaning.lean), [`PackedOps`](../src/PackedOps.lean), [`PackedDigits`](../src/PackedDigits.lean), [`Bernstein`](../src/Bernstein.lean), [`BernProgram`](../src/BernProgram.lean), [`BernProgramProof`](../src/BernProgramProof.lean), [`ScalarData`](../src/ScalarData.lean), `Tests00`–`Tests10`, [`AllPanels`](../src/AllPanels.lean), [`EndpointTests`](../src/EndpointTests.lean), [`PolynomialCertificate`](../src/PolynomialCertificate.lean), [`ScalarModel`](../src/ScalarModel.lean), [`ScalarEval`](../src/ScalarEval.lean), [`NormalCore`](../src/NormalCore.lean), [`PriceCriteria`](../src/PriceCriteria.lean), [`PanelChoice`](../src/PanelChoice.lean), [`PowerBounds`](../src/PowerBounds.lean), [`PointBounds`](../src/PointBounds.lean), [`StepBounds`](../src/StepBounds.lean), [`PricePanels`](../src/PricePanels.lean), [`ScalarSums`](../src/ScalarSums.lean), [`SeriesProof`](../src/SeriesProof.lean), [`BirthPanels`](../src/BirthPanels.lean), [`BirthCases`](../src/BirthCases.lean), [`FirstCases`](../src/FirstCases.lean), [`OtherCases`](../src/OtherCases.lean), [`Interior`](../src/Interior.lean) |
| Хвосты, сборка и сертифицированная очистка | [`TailProfiles`](../src/TailProfiles.lean), [`TailPrices`](../src/TailPrices.lean), [`TailMixed`](../src/TailMixed.lean), [`SmallTail`](../src/SmallTail.lean), [`LargeTail`](../src/LargeTail.lean), [`Selection`](../src/Selection.lean), [`FullCertificate`](../src/FullCertificate.lean) (`full`), [`Schedule`](../src/Schedule.lean), [`VerifiedSchedule`](../src/VerifiedSchedule.lean) (`schedule`), [`Analytic`](../src/Analytic.lean), [`CertifiedWindow`](../src/CertifiedWindow.lean), [`CertifiedClearing`](../src/CertifiedClearing.lean) (`independent_bound`), [`CertifiedInterval`](../src/CertifiedInterval.lean) (`interval_randomized`) |

---

## 7. Приватная рандомизация и адаптивные решения

Поскольку `independent_bound` справедлива для любого пространства с конечной мерой, добавление каждому пакету независимой личной метки с произвольным вероятностным законом $\rho$ на $U$ просто заменяет $[0, A]$ на $\mathbb{R} \times U$ с мерой-произведением $dx\,\rho(du)$, сохраняя полную массу $A$.

- **Эквивалентность с двухэтапной маркировкой.** [`OrderedSample.lean`](../src/OrderedSample.lean) применяет теорему Фубини при каждом фиксированном числе пакетов $n$ и показывает (`marked_level`), что интегрирование по $\mu \otimes \rho$ совпадает с выбором сначала координат пакетов, а затем одной независимой метки для каждого пакета (включая совпавшие координаты). Пополнение меры — допускающее все измеримые по Лебегу множества положений или пополнение произведения — выводится напрямую через `NullMeasurableSpace` в [`PrivateRandom`](../src/PrivateRandom.lean) и [`PrivateAccess`](../src/PrivateAccess.lean).
- **Адаптивные послотовые монетки.** Полагая $U = \mathbb{N} \to \mathbb{R}$ со счётным произведением `coins` независимых мер $\mathrm{Uniform}[0, 1]$, [`AdaptiveRandom`](../src/AdaptiveRandom.lean) задаёт протоколы, в которых вероятность передачи $p \in [0, 1]$ зависит от общей случайности, времени поступления, публичного слова и собственных прежних решений пакета. После $k$ окон сравнение $u_k < p$ использует строго свежую координату. [`RealizedCoins`](../src/RealizedCoins.lean) (`Adaptive.next_attempts`) и [`OnlineCoins`](../src/OnlineCoins.lean) (`Adaptive.online_attempts`) доказывают, что при фиксированных временах поступления и общем параметре совместная вероятность публичного слова, активности выбранных пакетов, их личных историй и заданного набора решений в следующем окне равна $\Pr(E) \prod p_i \prod (1 - p_i)$ — включая случаи $\Pr(E) = 0$ и $p_i \in \{0, 1\}$.

| Роль | Основные модули |
| --- | --- |
| Маркировка, двухэтапный закон и пополнение мер | [`OrderedSample`](../src/OrderedSample.lean), [`MarkDraw`](../src/MarkDraw.lean), [`PrivateRandom`](../src/PrivateRandom.lean), [`PrivateAccess`](../src/PrivateAccess.lean) |
| Счётные ленты монеток и адаптивные протоколы | [`FreshCoins`](../src/FreshCoins.lean), [`AdaptiveRandom`](../src/AdaptiveRandom.lean), [`TeamCoins`](../src/TeamCoins.lean), [`ActualHistory`](../src/ActualHistory.lean), [`RealizedCoins`](../src/RealizedCoins.lean), [`OnlineCoins`](../src/OnlineCoins.lean) |

---

## 8. От конечной очистки к произвольной остановке, полуоси и причинной устойчивости

### 8.1 Произвольная остановка через усиление

Протокол [`Stopped`](../src/PublicStop.lean) добавляет к `Policy` произвольный публичный предикат остановки `halt : History → Prop` (могущий зависеть от общей случайности и срабатывать даже на пустом слове). Для вывода $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ без требования полной очистки для конечного опыта (дерева `Script`) вводятся средний остаток $r = A - \mathbb{E}[D_T]$ и избыточный выигрыш $G = 40\,\mathbb{E}[D_T] - 21\,\mathbb{E}[T]$.

1. **Грубая оценка.** Конечное двоичное дробление по свежим разрядам метки очищает остаток из $k$ пакетов в среднем не более чем за $1 + 4k$ окон ([`BinaryCleanup`](../src/BinaryCleanup.lean)). Подходящее усечение в [`CleanupCut`](../src/CleanupCut.lean) и применение `FiniteEstimate` дают $40 A \le 21(\mathbb{E}[T] + 1 + 4r)$, то есть $G \le 21 + 44r$ ([`RoughBound`](../src/RoughBound.lean), [`AccessBlock`](../src/AccessBlock.lean)).
2. **Количественное усиление.** Если бы некоторый конечный блок $P$ имел $G > 0$, его остаток можно дополнить свежим пуассоновским входом до целого кратного массы $P$, взять много независимых копий и распределить оставшиеся пакеты по виртуальным группам с помощью свежих меток (без возни с изоморфизмами двоичных разрядов), повторно запуская $P$ на остатках. Поскольку добавление одного пакета меняет суммарный выигрыш по всем группам не более чем на $2D$, [`BinChange`](../src/BinChange.lean) и [`ResidualMix`](../src/ResidualMix.lean) сравнивают фактическое число оставшихся пакетов с пуассоновской величиной того же среднего через вторые моменты (не требуя независимости между группами).
3. **Противоречие.** Повторение этого шага $k$ раз даёт блок с остатком не более $mA$ и выигрышем не меньше $m k G / 2$ при некотором целом $m \ge 1$ ([`RepeatStage`](../src/RepeatStage.lean), [`StoppedBound`](../src/StoppedBound.lean)). При больших $k$ это противоречит $m k G / 2 \le 21 + 44 m A$, откуда $G \le 0$ — в том числе при $r = 0$.

### 8.2 Канонические пуассоновские процессы и полуось

Чтобы не ограничиваться абстрактным функционалом ожидания, [`CanonicalPoisson`](../src/CanonicalPoisson.lean) строит явную вероятностную меру `vectors μ` на $\Sigma_{n : \mathbb{N}} (\mathrm{Fin}\,n \to X)$ и проверяет её пуассоновский закон. [`StripProcess`](../src/StripProcess.lean) объединяет независимые выборки на единичных интервалах $(k, k+1]$ через `Measure.infinitePi`, а [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean) доказывает согласованность ограничений на все конечные отрезки $[0, a]$.

Для любого фиксированного запроса $S$ на полуоси — включая неограниченные множества и множества бесконечной меры — обрезанный счётчик $\min(|S \cap x_i|, 2)$ вдоль растущих префиксов $x_i$ не убывает и потому стабилизируется при достаточно больших $i$ ([`InfiniteScript`](../src/InfiniteScript.lean)). Ограниченная сходимость по длине префикса переносит $40\,\mathbb{E}[D_{\min(T, n)}] \le 21\,\mathbb{E}[\min(T, n)]$ на полуось, а монотонная сходимость по $n$ снимает горизонт ([`UnionBound`](../src/UnionBound.lean)), причём [`PublicClock`](../src/PublicClock.lean) отождествляет предел с первым моментом остановки (`∞`, если правило не срабатывает). Подставляя момент удостоверенной очистки $[0, A]$, получаем $D_T \ge N([0, A])$ почти наверное при $\mathbb{E}[T] < \infty$ ([`UnionClearance`](../src/UnionClearance.lean)), откуда $R \le 21/40$ ([`HalfLineRate`](../src/HalfLineRate.lean), [`CertifiedAccess`](../src/CertifiedAccess.lean)).

### 8.3 Причинная устойчивость, постоянная вероятность передачи и потери

Для причинного протокола, стартующего пустым при интенсивности $\lambda \ge 0$ (в окне $k+1$ запросы лежат в $[0, \lambda(k+1)]$), положим $Q_t = N_t - D_t$ — общее число недоставленных пакетов к моменту $t$. Оценка остановки на детерминированном горизонте $t$ даёт $\mathbb{E}[Q_t] \ge (\lambda - 21/40)t$ ([`CausalMean`](../src/CausalMean.lean)). При $Q_t / t \to 0$ по вероятности точный второй момент $\mathbb{E}[N_t^2] = (\lambda t)^2 + \lambda t$ влечёт $\mathbb{E}[Q_t]/t \to 0$, а значит $\lambda \le 21/40$ ([`CausalProbability`](../src/CausalProbability.lean)). Если сброшенные пакеты удаляются из физической очереди $B_t$ с накопленными потерями $L_t$ ($Q_t = B_t + L_t$), то сублинейность $\mathbb{E}[B_t]$ и $\mathbb{E}[L_t]/t \to \ell$ дают $\lambda - \ell \le 21/40$. [`OnlineAloha`](../src/OnlineAloha.lean) явно оформляет адаптивные протоколы с вентилем поступления и ALOHA с постоянной вероятностью передачи.

| Роль | Основные модули |
| --- | --- |
| Остановленные сценарии и публичное правило остановки | [`AccessScript`](../src/AccessScript.lean), [`PullScript`](../src/PullScript.lean), [`PublicStop`](../src/PublicStop.lean), [`ScriptTree`](../src/ScriptTree.lean) |
| Двоичная дочистка, грубая оценка и усиление | [`HalfCounts`](../src/HalfCounts.lean), [`BinaryCleanup`](../src/BinaryCleanup.lean), [`CleanupCut`](../src/CleanupCut.lean), [`RoughBound`](../src/RoughBound.lean), [`ReplicaLaw`](../src/ReplicaLaw.lean), [`AccessBlock`](../src/AccessBlock.lean), [`MarkedStage`](../src/MarkedStage.lean), [`ScriptBins`](../src/ScriptBins.lean), [`BinChange`](../src/BinChange.lean), [`ResidualMix`](../src/ResidualMix.lean), [`RepeatStage`](../src/RepeatStage.lean), [`StoppedBound`](../src/StoppedBound.lean), [`StoppedSeed`](../src/StoppedSeed.lean), [`StoppingLaw`](../src/StoppingLaw.lean), [`CertifiedStop`](../src/CertifiedStop.lean) |
| Канонические пуассоновские пространства и тождества средних | [`PacketSample`](../src/PacketSample.lean), [`IndependentPart`](../src/IndependentPart.lean), [`SampleOperations`](../src/SampleOperations.lean), [`SampleCount`](../src/SampleCount.lean), [`CountMoments`](../src/CountMoments.lean), [`CanonicalPoisson`](../src/CanonicalPoisson.lean), [`FreshCoordinate`](../src/FreshCoordinate.lean), [`ClearingIdentity`](../src/ClearingIdentity.lean), [`SampleIdentity`](../src/SampleIdentity.lean) |
| Стабилизация на полуоси, моменты остановки и скорость | [`JointRun`](../src/JointRun.lean), [`InfiniteScript`](../src/InfiniteScript.lean), [`UnionBound`](../src/UnionBound.lean), [`UnionClearance`](../src/UnionClearance.lean), [`HalfLineRate`](../src/HalfLineRate.lean), [`StripProcess`](../src/StripProcess.lean), [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean), [`PublicClock`](../src/PublicClock.lean), [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| Причинный доступ, потери и постоянная вероятность | [`CausalInput`](../src/CausalInput.lean), [`CausalMean`](../src/CausalMean.lean), [`CausalProbability`](../src/CausalProbability.lean), [`CausalHistory`](../src/CausalHistory.lean), [`OnlineAloha`](../src/OnlineAloha.lean) |

---

## 9. Девять проверяемых итоговых теорем

Скрипт полного аудита [`audit/Audit.lean`](../audit/Audit.lean) проверяет, что каждое объявление в `Aloha.*` зависит только от `propext`, `Classical.choice` и `Quot.sound`, сверяет явно развёрнутые сигнатуры (исключая случайные лишние гипотезы) и обходит термы доказательств всех 9 теорем ниже, подтверждая, что каждая из них действительно доходит до `Certificate.full`, всех 110 проверок узлов (`valid000`–`valid109`), всех 109 проверок промежутков (`panel000`–`panel108`), `Tail.small`, `Tail.large` и аналитической оценки траектории.

| № | Объявление (`Aloha.Reference.*`) | Содержание | Модуль |
| --- | --- | --- | --- |
| 1 | `interval_rate` | $A / \mathbb{E}[\tau] \le 0{,}525$ для конечной очистки $[0, A]$ с общей случайностью | [`CertifiedInterval`](../src/CertifiedInterval.lean) |
| 2 | `two_stage_bound` | $40 A \le 21 \mathbb{E}[\tau]$ с явной двухэтапной маркировкой (`markLevel`) | [`PrivateRandom`](../src/PrivateRandom.lean) |
| 3 | `Canonical.finite_stopping` | $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ на любом конечном пространстве (`vectors μ`) | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 4 | `Canonical.line_stopping` | $40\,\mathbb{E}[D_T] \le 21\,\mathbb{E}[T]$ на полуоси (`stream ρ`) | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 5 | `Canonical.full_rate` | $R \le 21/40$ по всем стратегиям и законам общей и личной случайности | [`CertifiedAccess`](../src/CertifiedAccess.lean) |
| 6 | `Canonical.stable` | $\lambda \le 21/40$ для причинного доступа при $Q_t / t \to 0$ по вероятности | [`PrivateAccess`](../src/PrivateAccess.lean) |
| 7 | `Canonical.online` | Та же оценка для адаптивных протоколов `Adaptive` с вентилем поступления | [`CanonicalHalfLine`](../src/CanonicalHalfLine.lean) |
| 8 | `Adaptive.persistent_bound` | Та же оценка для постоянной вероятности передачи $p \in [0, 1]$ | [`OnlineAloha`](../src/OnlineAloha.lean) |
| 9 | `HalfLine.loss_rate` | $\lambda - \ell \le 21/40$ при сублинейной очереди и средней скорости потерь $\ell$ | [`CausalMean`](../src/CausalMean.lean) |

Два дополнительных скрипта обеспечивают раздельный аудит: [`audit/AuditAnalytic.lean`](../audit/AuditAnalytic.lean) проверяет аналитическое ядро конечной очистки без импорта таблицы, а [`audit/AuditCertificate.lean`](../audit/AuditCertificate.lean) — привязку JSON и численный сертификат без импорта `finite_estimate`.
