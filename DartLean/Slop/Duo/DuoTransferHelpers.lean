module

public import DartLean.Slop.Distributive.DuoDistributiveHereditary
public import DartLean.Slop.Annihilators.CentralCover
public import DartLean.Slop.RingProperties.P_85.Def
public import DartLean.Slop.RingProperties.P_103.Def
public import DartLean.Slop.RingProperties.P_110.Def
public import DartLean.Slop.RingProperties.P_170.Def

@[expose] public section

/-! # The duo trick: transferring one-sided properties across a duo ring

In a left duo ring (`P_84.left`: every left ideal is two-sided) the map
`DistributiveQuasiDuo.opIdeal : Ideal R → Ideal Rᵐᵒᵖ` reads a left ideal as a right ideal with the
same underlying set.  It is an order embedding that preserves `⊥`, `⊤`, `⊓`, `⨅` and `⊔`, and maps
`⨆` into `⨆` from above.  So a property of the right-ideal lattice that restricts to sublattices of
this kind transfers from the right side to the left side.  This file records the lattice facts and
four instances:

* `P_110_left_of_duo` — CS (`PROP_000110`); also needs that a right direct summand of a left duo
  ring is two-sided (idempotents of a left duo ring are central);
* `P_103_left_of_duo` — finitely cogenerated (`PROP_000103`);
* `P_170_left_of_duo` — linearly compact (`PROP_000170`);
* `P_85_left_of_duo` — finite uniform dimension (`PROP_000085`).
-/

universe u

namespace DartLean

namespace DuoTransfer

open MulOpposite DistributiveQuasiDuo

variable {R : Type u} [Ring R]

theorem opIdeal_le_iff (hduo : P_84.left R) {I J : Ideal R} :
    opIdeal hduo I ≤ opIdeal hduo J ↔ I ≤ J :=
  ⟨fun h x hx => h (show unop (op x) ∈ I from hx), fun h _ hz => h hz⟩

theorem opIdeal_mono (hduo : P_84.left R) {I J : Ideal R} (h : I ≤ J) :
    opIdeal hduo I ≤ opIdeal hduo J :=
  (opIdeal_le_iff hduo).mpr h

theorem opIdeal_bot (hduo : P_84.left R) : opIdeal hduo (⊥ : Ideal R) = ⊥ := by
  ext z
  simp [mem_opIdeal]

theorem opIdeal_top (hduo : P_84.left R) : opIdeal hduo (⊤ : Ideal R) = ⊤ := by
  ext z
  simp [mem_opIdeal]

theorem opIdeal_eq_bot_iff (hduo : P_84.left R) {I : Ideal R} :
    opIdeal hduo I = ⊥ ↔ I = ⊥ := by
  rw [← opIdeal_bot hduo]
  exact (opIdeal_injective hduo).eq_iff

theorem opIdeal_iInf (hduo : P_84.left R) {ι : Sort*} (N : ι → Ideal R) :
    opIdeal hduo (⨅ i, N i) = ⨅ i, opIdeal hduo (N i) := by
  ext z
  simp [mem_opIdeal, Submodule.mem_iInf]

theorem opIdeal_biInf (hduo : P_84.left R) {ι : Type*} (s : Finset ι) (N : ι → Ideal R) :
    opIdeal hduo (⨅ i ∈ s, N i) = ⨅ i ∈ s, opIdeal hduo (N i) := by
  ext z
  simp [mem_opIdeal, Submodule.mem_iInf]

theorem iSup_opIdeal_le (hduo : P_84.left R) {ι : Sort*} (N : ι → Ideal R) :
    (⨆ i, opIdeal hduo (N i)) ≤ opIdeal hduo (⨆ i, N i) :=
  iSup_le fun i => opIdeal_mono hduo (le_iSup N i)

/-- A left ideal of `Rᵐᵒᵖ` (a right ideal of `R`) that is also closed under right multiplication in
`Rᵐᵒᵖ` is `opIdeal` of a left ideal of `R`. -/
theorem exists_opIdeal_eq (hduo : P_84.left R) (J : Ideal Rᵐᵒᵖ)
    (hJ : ∀ a b : Rᵐᵒᵖ, a ∈ J → a * b ∈ J) : ∃ D : Ideal R, opIdeal hduo D = J := by
  refine ⟨{ carrier := {r | op r ∈ J}
            zero_mem' := by simp
            add_mem' := fun {a b} ha hb => by simpa using J.add_mem ha hb
            smul_mem' := fun c x hx => by
              change op (c * x) ∈ J
              rw [op_mul]; exact hJ _ _ hx }, ?_⟩
  ext z
  change op (unop z) ∈ J ↔ z ∈ J
  rw [op_unop]

/-- In a left duo ring every right direct summand of `R` is two-sided: it is `e R` for an
idempotent `e`, and idempotents of a left duo ring are central. -/
theorem mul_mem_of_isCompl (hduo : P_84.left R) {D D' : Ideal Rᵐᵒᵖ} (h : IsCompl D D') :
    ∀ a b : Rᵐᵒᵖ, a ∈ D → a * b ∈ D := by
  obtain ⟨e, he, hmem⟩ := exists_isIdempotentElem_mem_iff_of_isCompl h
  have he' : unop e * unop e = unop e := by rw [← unop_mul, he.eq]
  have hc : ∀ b : Rᵐᵒᵖ, e * b = b * e := fun b => by
    apply op_injective.comp unop_injective |>.eq_iff.mp
    simp only [Function.comp, op_unop]
    apply unop_injective
    rw [unop_mul, unop_mul]
    exact (DuoDistributive.idem_comm_of_duo hduo he' (unop b)).symm
  intro a b ha
  rw [hmem] at ha ⊢
  rw [mul_assoc, ← hc, ← mul_assoc, ha]

/-- In a left duo ring a right direct summand of `R` is `opIdeal` of a left ideal. -/
theorem exists_opIdeal_eq_of_isCompl (hduo : P_84.left R) {D D' : Ideal Rᵐᵒᵖ}
    (h : IsCompl D D') : ∃ E : Ideal R, opIdeal hduo E = D :=
  exists_opIdeal_eq hduo D (mul_mem_of_isCompl hduo h)

/-- **Left duo ∧ right CS ⟹ left CS** (T_100586). -/
theorem P_110_left_of_duo (hduo : P_84.left R) (hcs : P_110.right R) : P_110.left R := by
  intro I hI
  have hI' : opIdeal hduo I ≠ ⊥ := fun h => hI ((opIdeal_eq_bot_iff hduo).mp h)
  obtain ⟨D', ⟨D'', hcompl⟩, hle, hess⟩ := hcs (opIdeal hduo I) hI'
  obtain ⟨D, rfl⟩ := exists_opIdeal_eq_of_isCompl hduo hcompl
  obtain ⟨Dc, rfl⟩ := exists_opIdeal_eq_of_isCompl hduo hcompl.symm
  refine ⟨D, ⟨Dc, ?_⟩, (opIdeal_le_iff hduo).mp hle, fun K hKD hK => ?_⟩
  · refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
    · apply opIdeal_injective hduo
      rw [opIdeal_inf, opIdeal_bot, ← disjoint_iff]
      exact hcompl.disjoint
    · apply opIdeal_injective hduo
      rw [opIdeal_sup, opIdeal_top, ← codisjoint_iff]
      exact hcompl.codisjoint
  · have := hess (opIdeal hduo K) (opIdeal_mono hduo hKD)
      (fun h => hK ((opIdeal_eq_bot_iff hduo).mp h))
    rw [← opIdeal_inf] at this
    exact fun h => this ((opIdeal_eq_bot_iff hduo).mpr h)

/-- **Left duo ∧ right finitely cogenerated ⟹ left finitely cogenerated** (mirror form of T_100587). -/
theorem P_103_left_of_duo (hduo : P_84.left R) (hfc : P_103.right R) : P_103.left R := by
  intro ι N hN
  obtain ⟨s, hs⟩ := hfc ι (fun i => opIdeal hduo (N i))
    (by rw [← opIdeal_iInf, hN, opIdeal_bot])
  exact ⟨s, (opIdeal_eq_bot_iff hduo).mp (by rw [opIdeal_biInf]; exact hs)⟩

/-- **Left duo ∧ right linearly compact ⟹ left linearly compact** (T_100588). -/
theorem P_170_left_of_duo (hduo : P_84.left R) (hlc : P_170.right R) : P_170.left R := by
  intro ι I c hfin
  obtain ⟨y, hy⟩ := hlc ι (fun i => opIdeal hduo (I i)) (fun i => op (c i)) fun s => by
    obtain ⟨x, hx⟩ := hfin s
    exact ⟨op x, fun i hi => by
      rw [mem_opIdeal, unop_sub, unop_op, unop_op]; exact hx i hi⟩
  exact ⟨unop y, fun i => by simpa [mem_opIdeal] using hy i⟩

/-- **Left duo ∧ right finite uniform dimension ⟹ left finite uniform dimension** (T_100589). -/
theorem P_85_left_of_duo (hduo : P_84.left R) (hfud : P_85.right R) : P_85.left R := by
  rintro ⟨f, hne, hind⟩
  refine hfud ⟨fun n => opIdeal hduo (f n),
    fun n h => hne n ((opIdeal_eq_bot_iff hduo).mp h), fun i => ?_⟩
  refine Disjoint.mono_right ?_ (?_ : Disjoint _ (opIdeal hduo (⨆ (j) (_ : j ≠ i), f j)))
  · exact iSup₂_le fun j hj => opIdeal_mono hduo (le_iSup₂ (f := fun j (_ : j ≠ i) => f j) j hj)
  · rw [disjoint_iff, ← opIdeal_inf, disjoint_iff.mp (hind i), opIdeal_bot]

end DuoTransfer

end DartLean
