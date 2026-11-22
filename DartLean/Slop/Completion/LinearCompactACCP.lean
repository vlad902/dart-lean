module

public import DartLean.Slop.Completion.LinearCompactSemiNoetherian


@[expose] public section

universe u

namespace DartLean

/-! # A commutative linearly compact ring with ACC on principal ideals is semi-Noetherian

Throughout `R` is commutative and linearly compact (`IsLinearlyCompact R R`, discrete topology)
and `J = Ring.jacobson R`.

* `LCACCP.iInf_sup_le` (*chain property*): for a descending chain `A₀ ⊇ A₁ ⊇ ⋯` and any ideal `K`,
  `⋂ₙ (K + Aₙ) = K + ⋂ₙ Aₙ`.
* `LCACCP.exists_seq` (*Mittag-Leffler*): an inverse system of nonempty cosets `Xₙ` along the
  maps `b ↦ uₙ b` has a compatible thread.
* `LCACCP.eq_zero_of_mem_span_prodSeq` (*CHAIN*): with ACC on principal ideals, for `tₙ ∈ J`,
  `⋂ₙ t₀⋯tₙ₋₁ R = 0`.
* `LCACCP.hasMaxSubmodules`: every nonzero ideal `I` has a maximal submodule.  Otherwise pick
  `0 ≠ a ∈ I` and an ideal `B` maximal with `a ∉ B`; since `R ⧸ J` is semisimple, a module
  with no maximal submodule is not killed by `J`, which lets one choose `tₙ ∈ J` with
  `t₀⋯tₙ I ⊄ B` for every `n`.  Then `a ∈ B + t₀⋯tₙ R` for all `n` (maximality of `B`), so
  `a ∈ B + ⋂ₙ t₀⋯tₙ R = B` (chain property, CHAIN), a contradiction.
-/

namespace LCACCP

variable {R : Type u} [CommRing R]

/-! ### Cosets -/

/-- `S` is a coset `c + K` of an ideal `K`. -/
def IsCoset (S : Set R) : Prop := ∃ c : R, ∃ K : Ideal R, ∀ x, x ∈ S ↔ x - c ∈ K

theorem IsCoset.image_mul {S : Set R} (h : IsCoset S) (u : R) : IsCoset ((u * ·) '' S) := by
  obtain ⟨c, K, hK⟩ := h
  refine ⟨u * c, Ideal.span {u} * K, fun x => ?_⟩
  rw [Ideal.mem_span_singleton_mul]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y - c, (hK y).mp hy, by ring⟩
  · rintro ⟨z, hz, hzx⟩
    refine ⟨c + z, (hK _).mpr (by simpa using hz), ?_⟩
    linear_combination hzx

theorem IsCoset.inter {S S' : Set R} (h : IsCoset S) (h' : IsCoset S') {x₀ : R} (hx : x₀ ∈ S)
    (hx' : x₀ ∈ S') : IsCoset (S ∩ S') := by
  obtain ⟨c, K, hK⟩ := h
  obtain ⟨c', K', hK'⟩ := h'
  refine ⟨x₀, K ⊓ K', fun x => ?_⟩
  have e1 : x - c = (x - x₀) + (x₀ - c) := by ring
  have e2 : x - c' = (x - x₀) + (x₀ - c') := by ring
  have h1 := (hK x₀).mp hx
  have h2 := (hK' x₀).mp hx'
  simp only [Set.mem_inter_iff, hK, hK', Submodule.mem_inf, e1, e2]
  rw [K.add_mem_iff_left h1, K'.add_mem_iff_left h2]

/-- A descending chain of nonempty cosets in a linearly compact ring has a common point. -/
theorem iInter_nonempty (hlc : IsLinearlyCompact R R) (S : ℕ → Set R) (hS : ∀ n, IsCoset (S n))
    (hne : ∀ n, (S n).Nonempty) (hanti : ∀ n, S (n + 1) ⊆ S n) : (⋂ n, S n).Nonempty := by
  choose c K hK using hS
  have hmono : Antitone S := antitone_nat_of_succ_le hanti
  obtain ⟨x, hx⟩ := hlc.system K c fun s => by
    obtain ⟨y, hy⟩ := hne (s.sup id)
    exact ⟨y, fun i hi => (hK i y).mp (hmono (Finset.le_sup (f := id) hi) hy)⟩
  exact ⟨x, Set.mem_iInter.mpr fun n => (hK n x).mpr (hx n)⟩

/-! ### Mittag-Leffler -/

/-- `img u X k n` is the image of `X (n + k)` in `X n` under `b ↦ uₙ ⋯ uₙ₊ₖ₋₁ b`. -/
def img (u : ℕ → R) (X : ℕ → Set R) : ℕ → ℕ → Set R
  | 0 => X
  | k + 1 => fun n => (u n * ·) '' img u X k (n + 1)

section ML

variable (u : ℕ → R) (X : ℕ → Set R) (hX : ∀ n, IsCoset (X n)) (hne : ∀ n, (X n).Nonempty)
  (hmap : ∀ n, ∀ b ∈ X (n + 1), u n * b ∈ X n)

include hX in
theorem img_isCoset : ∀ k n, IsCoset (img u X k n)
  | 0, n => hX n
  | k + 1, n => (img_isCoset k (n + 1)).image_mul (u n)

include hne in
theorem img_nonempty : ∀ k n, (img u X k n).Nonempty
  | 0, n => hne n
  | k + 1, n => (img_nonempty k (n + 1)).image _

include hmap in
theorem img_succ_subset : ∀ k n, img u X (k + 1) n ⊆ img u X k n
  | 0, n => by
    rintro _ ⟨b, hb, rfl⟩
    exact hmap n b hb
  | k + 1, n => Set.image_mono (img_succ_subset k (n + 1))

include hX hne hmap

/-- **Mittag-Leffler for linearly compact rings.** -/
theorem exists_seq (hlc : IsLinearlyCompact R R) :
    ∃ b : ℕ → R, (∀ n, b n ∈ X n) ∧ ∀ n, b n = u n * b (n + 1) := by
  set T : ℕ → Set R := fun n => ⋂ k, img u X k n with hT
  have hTne : ∀ n, (T n).Nonempty := fun n =>
    iInter_nonempty hlc (fun k => img u X k n) (fun k => img_isCoset u X hX k n)
      (fun k => img_nonempty u X hne k n) (fun k => img_succ_subset u X hmap k n)
  have hanti : ∀ n, Antitone fun k => img u X k n := fun n =>
    antitone_nat_of_succ_le fun k => img_succ_subset u X hmap k n
  have hlift : ∀ n, ∀ b : T n, ∃ c : T (n + 1), (b : R) = u n * c := by
    rintro n ⟨b, hb⟩
    rw [Set.mem_iInter] at hb
    have hpre : ∀ k, ∃ c ∈ img u X k (n + 1), u n * c = b := fun k => hb (k + 1)
    obtain ⟨c₀, -, hc₀⟩ := hpre 0
    let Z : ℕ → Set R := fun k => img u X k (n + 1) ∩ {c | u n * c = b}
    have hsol : IsCoset {c : R | u n * c = b} :=
      ⟨c₀, LinearMap.ker (LinearMap.mulLeft R (u n)), fun x => by
        simp [LinearMap.mem_ker, mul_sub, hc₀, sub_eq_zero]⟩
    obtain ⟨c, hc⟩ := iInter_nonempty hlc Z
      (fun k => by
        obtain ⟨c, hc, hcb⟩ := hpre k
        exact (img_isCoset u X hX k (n + 1)).inter hsol hc hcb)
      (fun k => by
        obtain ⟨c, hc, hcb⟩ := hpre k
        exact ⟨c, hc, hcb⟩)
      (fun k => Set.inter_subset_inter_left _ (img_succ_subset u X hmap k (n + 1)))
    rw [Set.mem_iInter] at hc
    exact ⟨⟨c, Set.mem_iInter.mpr fun k => (hc k).1⟩, ((hc 0).2).symm⟩
  choose L hL using hlift
  obtain ⟨b₀, hb₀⟩ := hTne 0
  let s : (n : ℕ) → T n := fun n => Nat.rec ⟨b₀, hb₀⟩ (fun n bn => L n bn) n
  have hb : ∀ n, (s n).val = u n * (s (n + 1)).val := fun n => by
    have e : s (n + 1) = L n (s n) := rfl
    rw [e]; exact hL n (s n)
  refine ⟨fun n => (s n).val, fun n => ?_, hb⟩
  have := (s n).property
  rw [Set.mem_iInter] at this
  exact this 0

end ML

/-! ### CHAIN -/

/-- `prodSeq t n = t₀ t₁ ⋯ tₙ₋₁`. -/
def prodSeq (t : ℕ → R) : ℕ → R
  | 0 => 1
  | n + 1 => prodSeq t n * t n

/-- **CHAIN.** In a commutative linearly compact ring with ACC on principal ideals, for
`tₙ ∈ J(R)`, `⋂ₙ t₀⋯tₙ₋₁ R = 0`. -/
theorem eq_zero_of_mem_span_prodSeq (hlc : IsLinearlyCompact R R)
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) (t : ℕ → R)
    (ht : ∀ n, t n ∈ Ring.jacobson R) (a : R) (ha : ∀ n, a ∈ Ideal.span {prodSeq t n}) :
    a = 0 := by
  let X : ℕ → Set R := fun n => {b | prodSeq t n * b = a}
  have hc : ∀ n, ∃ c, prodSeq t n * c = a := fun n => by
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp (ha n)
    exact ⟨c, by rw [mul_comm, hc]⟩
  choose c hc using hc
  have hX : ∀ n, IsCoset (X n) := fun n =>
    ⟨c n, LinearMap.ker (LinearMap.mulLeft R (prodSeq t n)), fun x => by
      simp [X, LinearMap.mem_ker, mul_sub, hc n, sub_eq_zero]⟩
  have hne : ∀ n, (X n).Nonempty := fun n => ⟨c n, hc n⟩
  have hmap : ∀ n, ∀ b ∈ X (n + 1), t n * b ∈ X n := fun n b hb => by
    change prodSeq t n * t n * b = a at hb
    change prodSeq t n * (t n * b) = a
    rw [← mul_assoc, hb]
  obtain ⟨b, hbX, hb⟩ := exists_seq t X hX hne hmap hlc
  let f : ℕ →o {I : Ideal R // I.IsPrincipal} :=
    ⟨fun n => ⟨Ideal.span {b n}, ⟨b n, rfl⟩⟩, monotone_nat_of_le_succ fun n => by
      change Ideal.span {b n} ≤ Ideal.span {b (n + 1)}
      rw [Ideal.span_singleton_le_span_singleton, hb n]
      exact dvd_mul_left _ _⟩
  obtain ⟨n, hn⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hacc f
  have heq : Ideal.span {b (n + 1)} = Ideal.span {b n} :=
    (congrArg Subtype.val (hn (n + 1) (Nat.le_succ n))).symm
  have hmem : b (n + 1) ∈ Ideal.span {b n} := heq ▸ Ideal.mem_span_singleton_self _
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hmem
  have hu : IsUnit (t n * -r + 1) :=
    Ring.mem_jacobson_iff.mp (ht n) (-r)
  have h0 : (t n * -r + 1) * b (n + 1) = 0 := by
    rw [hb n] at hr
    linear_combination -hr
  have hb0 : b (n + 1) = 0 := (hu.mul_right_eq_zero).mp h0
  have := hbX (n + 1)
  change prodSeq t (n + 1) * b (n + 1) = a at this
  rw [← this, hb0, mul_zero]

/-! ### Chain property -/

/-- **Chain property** of a linearly compact ring: `⋂ₙ (K + Aₙ) = K + ⋂ₙ Aₙ` for a descending
chain `Aₙ`. -/
theorem iInf_sup_le (hlc : IsLinearlyCompact R R) (K : Ideal R) (A : ℕ → Ideal R)
    (hA : Antitone A) : (⨅ n, (K ⊔ A n)) ≤ K ⊔ ⨅ n, A n := by
  intro z hz
  have hz' : ∀ n, ∃ k ∈ K, ∃ y ∈ A n, k + y = z := fun n =>
    Submodule.mem_sup.mp ((Submodule.mem_iInf _).mp hz n)
  choose k hk y hy hky using hz'
  obtain ⟨x, hx⟩ := hlc.system (ι := Option ℕ) (fun o => o.elim K A)
    (fun o => o.elim z fun _ => 0) fun s => by
      refine ⟨y (s.sup fun o => o.getD 0), ?_⟩
      rintro (_ | i) hi
      · have e : y (s.sup fun o => o.getD 0) - z = -k (s.sup fun o => o.getD 0) := by
          rw [← hky (s.sup fun o => o.getD 0)]; ring
        simpa [e] using hk (s.sup fun o => o.getD 0)
      · have hle : i ≤ s.sup fun o => o.getD 0 :=
          Finset.le_sup (f := fun o => o.getD 0) hi
        simpa using hA hle (hy _)
  have hxA : x ∈ ⨅ n, A n := (Submodule.mem_iInf _).mpr fun n => by simpa using hx (some n)
  have hzx : z - x ∈ K := by
    have := neg_mem (hx none)
    simpa using this
  exact Submodule.mem_sup.mpr ⟨z - x, hzx, x, hxA, by abel⟩

/-! ### Semi-Noetherian -/

/-- A coatom of `Submodule R I`, for an ideal `I`, gives a maximal submodule of `I` in `P_176`'s
form. -/
theorem exists_max_of_isCoatom {I : Ideal R} {C : Submodule R I} (hC : IsCoatom C) :
    ∃ W : Ideal R, W ≤ I ∧ W ≠ I ∧ ∀ W' : Ideal R, W ≤ W' → W' ≤ I → W' = W ∨ W' = I := by
  have hinj := I.injective_subtype
  refine ⟨C.map I.subtype, Submodule.map_subtype_le _ _, fun h => hC.1 ?_, fun W' h1 h2 => ?_⟩
  · apply Submodule.map_injective_of_injective hinj
    rw [h, Submodule.map_subtype_top]
  · have hW' : (Submodule.comap I.subtype W').map I.subtype = W' := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr h2]
    have hle : C ≤ Submodule.comap I.subtype W' := by
      rw [← Submodule.comap_map_eq_of_injective hinj C]
      exact Submodule.comap_mono h1
    rcases hle.eq_or_lt with he | hlt
    · left; rw [← hW', ← he]
    · right; rw [← hW', hC.2 _ hlt, Submodule.map_subtype_top]

/-- If `p · I ⊄ B` but `p J I ⊆ B`, then `I` has a maximal submodule: `p I + B / B` is a
nonzero module killed by `J`, hence semisimple (`R ⧸ J` is semisimple), hence has a maximal
submodule, which pulls back to `I`. -/
theorem exists_max_of_jacobson (hlc : IsLinearlyCompact R R) (I B : Ideal R) (p : R)
    (hp : ∃ i ∈ I, p * i ∉ B) (hJ : ∀ t ∈ Ring.jacobson R, ∀ i ∈ I, p * t * i ∈ B) :
    ∃ W : Ideal R, W ≤ I ∧ W ≠ I ∧ ∀ W' : Ideal R, W ≤ W' → W' ≤ I → W' = W ∨ W' = I := by
  let g : I →ₗ[R] R ⧸ B := (B.mkQ.comp (LinearMap.mulLeft R p)).comp I.subtype
  let N := LinearMap.range g
  let g' : I →ₗ[R] N := g.rangeRestrict
  have hg' : Function.Surjective g' := g.surjective_rangeRestrict
  have htors : Module.IsTorsionBySet R N (Ring.jacobson R : Set R) := by
    rintro ⟨_, ⟨i, rfl⟩⟩ ⟨t, ht⟩
    apply Subtype.ext
    change t • g i = 0
    rw [← map_smul]
    change (Submodule.Quotient.mk (p * (t * (i : R))) : R ⧸ B) = 0
    rw [Submodule.Quotient.mk_eq_zero, ← mul_assoc]
    exact hJ t ht i i.property
  have := isSemisimpleRing_quotient_jacobson hlc
  let := htors.module
  have : IsSemisimpleModule (R ⧸ Ring.jacobson R) N := inferInstance
  have hss : IsSemisimpleModule R N := htors.isSemisimpleModule_iff.mp this
  have hnt : Nontrivial N := by
    obtain ⟨i, hi, hpi⟩ := hp
    refine ⟨⟨g' ⟨i, hi⟩, 0, fun h => hpi ?_⟩⟩
    have h' : g ⟨i, hi⟩ = 0 := congrArg Subtype.val h
    change (Submodule.Quotient.mk (p * i) : R ⧸ B) = 0 at h'
    exact (Submodule.Quotient.mk_eq_zero _).mp h'
  obtain ⟨C₀, hC₀, -⟩ :=
    (IsCoatomic.eq_top_or_exists_le_coatom (⊥ : Submodule R N)).resolve_left bot_ne_top
  refine exists_max_of_isCoatom (C := C₀.comap g') ⟨fun h => hC₀.1 ?_, fun X hX => ?_⟩
  · rw [← Submodule.map_comap_eq_of_surjective hg' C₀, h, Submodule.map_top,
      LinearMap.range_eq_top.mpr hg']
  · have hker : LinearMap.ker g' ≤ X := fun x hx => hX.le (by
      rw [Submodule.mem_comap, LinearMap.mem_ker.mp hx]; exact C₀.zero_mem)
    have hlt : C₀ < X.map g' := by
      have h1 : C₀ ≤ X.map g' :=
        calc C₀ = (C₀.comap g').map g' := (Submodule.map_comap_eq_of_surjective hg' C₀).symm
        _ ≤ X.map g' := Submodule.map_mono hX.le
      refine lt_of_le_of_ne h1 fun h => hX.ne ?_
      rw [h, Submodule.comap_map_eq_self hker]
    rw [← Submodule.comap_map_eq_self hker, hC₀.2 _ hlt, Submodule.comap_top]

/-- Existence of an ideal maximal among those not containing `a ≠ 0`. -/
theorem exists_maximal_not_mem {a : R} (ha : a ≠ 0) :
    ∃ B : Ideal R, a ∉ B ∧ ∀ C : Ideal R, B ≤ C → a ∉ C → C = B := by
  obtain ⟨B, -, hB⟩ := zorn_le_nonempty₀ {B : Ideal R | a ∉ B} (fun c hcS hc y hy => by
    refine ⟨sSup c, fun h => ?_, fun z hz => le_sSup hz⟩
    obtain ⟨w, hw, haw⟩ := (Submodule.mem_sSup_of_directed ⟨y, hy⟩ hc.directedOn).mp h
    exact hcS hw haw) ⊥ (by simpa using ha)
  exact ⟨B, hB.1, fun C hBC haC => le_antisymm (hB.2 haC hBC) hBC⟩

/-- **A commutative linearly compact ring with ACC on principal ideals is semi-Noetherian.** -/
theorem hasMaxSubmodules (hlc : IsLinearlyCompact R R)
    (hacc : WellFoundedGT {I : Ideal R // I.IsPrincipal}) : HasMaxSubmodules R R := by
  intro I hI
  by_contra hno
  obtain ⟨a, haI, ha0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨B, haB, hBmax⟩ := exists_maximal_not_mem ha0
  have step : ∀ p : R, (∃ i ∈ I, p * i ∉ B) → ∃ t ∈ Ring.jacobson R, ∃ i ∈ I, p * t * i ∉ B := by
    intro p hp
    by_contra h
    push Not at h
    exact hno (exists_max_of_jacobson hlc I B p hp h)
  choose T hTJ hT using step
  let q : ℕ → {p : R // ∃ i ∈ I, p * i ∉ B} := fun n =>
    Nat.rec ⟨1, a, haI, by simpa using haB⟩ (fun _ qn => ⟨qn.val * T qn.val qn.property, hT qn.val qn.property⟩) n
  let t : ℕ → R := fun n => T (q n).val (q n).property
  have hq : ∀ n, prodSeq t n = (q n).val := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => change prodSeq t n * t n = (q n).val * T (q n).val (q n).property; rw [ih]
  let A : ℕ → Ideal R := fun n => Ideal.span {prodSeq t n}
  have hA : Antitone A := antitone_nat_of_succ_le fun n => by
    change Ideal.span {prodSeq t n * t n} ≤ Ideal.span {prodSeq t n}
    rw [Ideal.span_singleton_le_span_singleton]
    exact dvd_mul_right _ _
  have hmem : ∀ n, a ∈ B ⊔ A n := fun n => by
    by_contra h
    have heq := hBmax (B ⊔ A n) le_sup_left h
    obtain ⟨i, hi, hpi⟩ := (q n).property
    apply hpi
    have : (q n).val * i ∈ A n := by
      rw [← hq]; exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    have h2 := (le_sup_right : A n ≤ B ⊔ A n) this
    rwa [heq] at h2
  have hbot : (⨅ n, A n) = ⊥ := eq_bot_iff.mpr fun x hx =>
    (Submodule.mem_bot R).mpr (eq_zero_of_mem_span_prodSeq hlc hacc t (fun n => hTJ _ _) x
      fun n => (Submodule.mem_iInf _).mp hx n)
  have := iInf_sup_le hlc B A hA ((Submodule.mem_iInf _).mpr hmem)
  rw [hbot, sup_bot_eq] at this
  exact haB this

end LCACCP

end DartLean
