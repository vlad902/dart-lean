module

public import DartLean.Slop.ChainConditions.Goldie
public import DartLean.Slop.ChainConditions.InvertibleIdealLenagan
public import DartLean.Slop.ChainConditions.ReducedRankNilpotent
public import DartLean.Slop.ChainConditions.SingularAnnihilatorDescent
public import DartLean.Slop.FPF.FPFLocalTrace
public import DartLean.Slop.FPF.FPFNoetherianDivisible
public import DartLean.Slop.FPF.FPFNoetherianOre
public import DartLean.Slop.FPF.FPFSocleFinite
public import DartLean.Slop.Injectivity.HullSemisimpleRep
public import DartLean.Slop.Radicals.FisherNilSubring
public import DartLean.Slop.Regular.BiregularPatching
public import DartLean.Slop.RingTheorems.T_10
public import DartLean.Slop.RingTheorems.T_102271

@[expose] public section

/-! # Test modules and nice ideals in left FPF rings

The first part applies the FPF property to a few finitely generated modules. The second uses this
to study minimal two-sided ideals, called nice, in left FPF, right Noetherian rings. -/

universe u

namespace DartLean.CrossedFPF

section TestModules

/-! ## Test modules in left FPF rings

Each result applies the FPF property to one finitely generated module: a pushout
(`trace_pushout`), a presentation (`exists_ideal_le_of_relations`), and the modules behind the
two facts that essential left ideals contain nonzero ideals (`exists_ideal_le_inf`) and that an
ideal meeting every nonzero ideal is essential (`isEssential_of_meets_ideals`).
-/

variable {S : Type u} [Ring S]

/-- The trace of a faithful `Sⁿ ⧸ L` is `S`: if every solution `p` of the relations in `L` has its
coordinates in the two-sided ideal `K`, then `1 ∈ K`. -/
private theorem one_mem_of_faithful (h79 : P_79.{u}.left S) {n : ℕ}
    (L : Submodule S (Fin n → S)) (hf : FaithfulSMul S ((Fin n → S) ⧸ L))
    (K : TwoSidedIdeal S)
    (hK : ∀ p : Fin n → S, (∀ x ∈ L, ∑ i, x i * p i = 0) → ∀ i, p i ∈ K) : (1 : S) ∈ K := by
  obtain ⟨m, g, q, hg, hsum⟩ := FPFTrace.exists_sum_eq_one h79 L hf
  have hexp : ∀ j (x : Fin n → S), g j x = ∑ i, x i * g j (Pi.single i 1) := fun j x => by
    conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  rw [← hsum]
  refine sum_mem fun j _ => ?_
  rw [hexp]
  exact sum_mem fun i _ => K.mul_mem_left _ _
    (hK (fun i => g j (Pi.single i 1)) (fun x hx => by rw [← hexp]; exact hg j x hx) i)

/-- **Pushout test.** Let `a` be left regular modulo `P`, and let `f₁, …, fₖ` be killed by `P` on
the left. Then the solutions of `fᵢ t = a wᵢ` with `P wᵢ = 0` generate the unit ideal. -/
theorem trace_pushout (h79 : P_79.{u}.left S) (P : Ideal S) [P.IsTwoSided] {k : ℕ} (a : S)
    (ha : ∀ b, b * a ∈ P → b ∈ P) (f : Fin k → S) (hf : ∀ p ∈ P, ∀ i, p * f i = 0)
    (K : TwoSidedIdeal S)
    (hK : ∀ (t : S) (w : Fin k → S), (∀ p ∈ P, ∀ i, p * w i = 0) →
      (∀ i, f i * t = a * w i) → t ∈ K ∧ ∀ i, w i ∈ K) : (1 : S) ∈ K := by
  let L : Submodule S (Fin (k + 1) → S) :=
    { carrier := {x | ∃ b : Fin k → S, (∀ i, x i.succ - b i * a ∈ P) ∧ x 0 = -∑ i, b i * f i}
      add_mem' := by
        rintro x y ⟨b, hb, hx⟩ ⟨c, hc, hy⟩
        refine ⟨b + c, fun i => ?_, ?_⟩
        · rw [Pi.add_apply, Pi.add_apply, add_mul, add_sub_add_comm]
          exact P.add_mem (hb i) (hc i)
        · simp only [Pi.add_apply, hx, hy, add_mul, Finset.sum_add_distrib, neg_add]
      zero_mem' := ⟨0, fun i => by simp, by simp⟩
      smul_mem' := by
        rintro r x ⟨b, hb, hx⟩
        refine ⟨r • b, fun i => ?_, ?_⟩
        · simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sub]
          exact P.mul_mem_left r (hb i)
        · simp only [Pi.smul_apply, smul_eq_mul, hx, mul_neg, Finset.mul_sum, mul_assoc] }
  have hfaith : FaithfulSMul S ((Fin (k + 1) → S) ⧸ L) := by
    refine ⟨fun {r₁ r₂} h => sub_eq_zero.mp ?_⟩
    have hm := h (Submodule.Quotient.mk (Pi.single 0 1))
    rw [← sub_eq_zero, ← sub_smul, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨b, hb, h0⟩ := hm
    have hbP : ∀ i, b i ∈ P := fun i => ha _ (by
      simpa [Fin.succ_ne_zero] using hb i)
    simpa [fun i => hf _ (hbP i) i] using h0
  have hp : ∀ p : Fin (k + 1) → S, (∀ x ∈ L, ∑ i, x i * p i = 0) → ∀ i, p i ∈ K := by
    intro p hp
    have hw : ∀ q ∈ P, ∀ i : Fin k, q * p i.succ = 0 := by
      intro q hq i
      have hmem : Pi.single i.succ q ∈ L := by
        refine ⟨0, fun j => ?_, by simp [(Fin.succ_ne_zero i).symm]⟩
        by_cases hj : j = i
        · subst hj; simpa using hq
        · simp [hj]
      simpa [Pi.single_apply, ite_mul] using hp _ hmem
    have hrel : ∀ i, f i * p 0 = a * p i.succ := by
      intro i
      have hmem : Pi.single i.succ a - Pi.single 0 (f i) ∈ L := by
        refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
        · by_cases hj : j = i
          · subst hj; simp [Fin.succ_ne_zero]
          · simp [hj, Fin.succ_ne_zero]
        · simp [(Fin.succ_ne_zero i).symm, Pi.single_apply, ite_mul]
      have := hp _ hmem
      simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at this
      exact (sub_eq_zero.mp this).symm
    obtain ⟨ht, hwK⟩ := hK (p 0) (fun i => p i.succ) hw hrel
    exact Fin.cases ht hwK
  exact one_mem_of_faithful h79 L hfaith K hp

/-- **Presentation test.** If the solutions of the relations `L` lie in a proper two-sided ideal,
then `Sⁿ ⧸ L` is not faithful: `Iⁿ ⊆ L` for a nonzero two-sided ideal `I`. -/
theorem exists_ideal_le_of_relations (h79 : P_79.{u}.left S) {n : ℕ}
    (L : Submodule S (Fin n → S)) (K : TwoSidedIdeal S) (hK1 : (1 : S) ∉ K)
    (hK : ∀ p : Fin n → S, (∀ x ∈ L, ∑ i, x i * p i = 0) → ∀ i, p i ∈ K) :
    ∃ I : Ideal S, I.IsTwoSided ∧ I ≠ ⊥ ∧ ∀ x : Fin n → S, (∀ i, x i ∈ I) → x ∈ L := by
  refine ⟨Module.annihilator S ((Fin n → S) ⧸ L), inferInstance, fun h => hK1 ?_, fun x hx => ?_⟩
  · exact one_mem_of_faithful h79 L (Module.annihilator_eq_bot.mp h) K hK
  · rw [pi_eq_sum_univ' x]
    refine L.sum_mem fun i _ => (Submodule.Quotient.mk_eq_zero L).mp ?_
    rw [Submodule.Quotient.mk_smul]
    exact Module.mem_annihilator.mp (hx i) _

/-- Element form of `exists_ideal_le_inf`: some nonzero `x ∈ G` has `x S ⊆ E`. -/
theorem exists_mem_forall_mul_mem (h79 : P_79.{u}.left S) {N : Ideal S} [N.IsTwoSided] {k : ℕ}
    (hN : N ^ k = ⊥) (hZ : ∀ x, IsEssential (leftAnnihilator {x}) → x ∈ N)
    {E G : Ideal S} (hE : IsEssential E) [G.IsTwoSided] (hG : G ≠ ⊥) :
    ∃ x ∈ G, x ≠ 0 ∧ ∀ s, x * s ∈ E := by
  by_contra! hcon
  apply hG
  obtain ⟨n, s₁, z₁, s₂, z₂, h1, h2, hsum⟩ :=
    FPFRegular.exists_sum_eq_one_of_faithful h79 E G (fun r hr hr' => by
      by_contra h0
      obtain ⟨s, hs⟩ := hcon r (by simpa using hr' 1) h0
      exact hs (hr s))
  have hz : ∀ i, z₁ i ∈ N := fun i => hZ _ (hE.mono fun l hl =>
    mem_leftAnnihilator_singleton.mpr (h1 i l hl))
  set a := ∑ i, s₁ i * z₁ i with ha
  have haN : a ∈ N := N.sum_mem fun i _ => N.mul_mem_left _ (hz i)
  have hu : IsUnit (1 - a) := FPFNoeth.isUnit_one_sub_of_mem hN haN
  rw [Finset.sum_add_distrib, ← ha] at hsum
  have hb : 1 - a = ∑ i, s₂ i * z₂ i := by rw [← hsum]; abel
  refine (Submodule.eq_bot_iff _).mpr fun g hg => ?_
  have : g * (1 - a) = 0 := by
    rw [hb, Finset.mul_sum]
    exact Finset.sum_eq_zero fun i _ => by
      rw [← mul_assoc]; exact h2 i _ (G.mul_mem_right _ hg)
  exact hu.mul_left_eq_zero.mp this

/-- In a left FPF ring whose left singular elements lie in a nilpotent ideal, an essential left
ideal meets every nonzero two-sided ideal in a nonzero two-sided ideal. -/
theorem exists_ideal_le_inf (h79 : P_79.{u}.left S) {N : Ideal S} [N.IsTwoSided] {k : ℕ}
    (hN : N ^ k = ⊥) (hZ : ∀ x, IsEssential (leftAnnihilator {x}) → x ∈ N)
    {E G : Ideal S} (hE : IsEssential E) [G.IsTwoSided] (hG : G ≠ ⊥) :
    ∃ I : Ideal S, I.IsTwoSided ∧ I ≠ ⊥ ∧ I ≤ E ⊓ G := by
  obtain ⟨x, hxG, hx0, hxE⟩ := exists_mem_forall_mul_mem h79 hN hZ hE hG
  refine ⟨Ideal.span (Set.range fun s => x * s), ⟨fun t hy => ?_⟩, fun h => hx0 ?_,
    Ideal.span_le.mpr ?_⟩
  · induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨s, rfl⟩ := hy
      exact Ideal.subset_span ⟨s * t, (mul_assoc _ _ _).symm⟩
    | zero => simp
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul r y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ r hy
  · exact (Submodule.eq_bot_iff _).mp h x (Ideal.subset_span ⟨1, mul_one x⟩)
  · rintro _ ⟨s, rfl⟩
    exact ⟨hxE s, G.mul_mem_right _ hxG⟩

/-- In a left FPF ring, a two-sided ideal meeting every nonzero two-sided ideal is essential as a
left ideal. -/
theorem isEssential_of_meets_ideals (h79 : P_79.{u}.left S) (T : Ideal S) [T.IsTwoSided]
    (hT : ∀ G : Ideal S, G.IsTwoSided → G ≠ ⊥ → T ⊓ G ≠ ⊥) : IsEssential T := by
  classical
  obtain ⟨Y, hdisj, hess⟩ := exists_disjoint_sup_essential T
  let c : Ideal S :=
    { carrier := {x | ∀ s, x * s ∈ Y}
      add_mem' := fun ha hb s => by rw [add_mul]; exact Y.add_mem (ha s) (hb s)
      zero_mem' := fun s => by simp
      smul_mem' := fun r x hx s => by
        rw [smul_eq_mul, mul_assoc]; exact Y.smul_mem r (hx s) }
  have hc2 : c.IsTwoSided := ⟨fun s hx t => by rw [mul_assoc]; exact hx _⟩
  have hc : c = ⊥ := by
    by_contra h
    refine hT c hc2 h ((Submodule.eq_bot_iff _).mpr fun x hx => ?_)
    exact Submodule.disjoint_def.mp hdisj x hx.1 (by simpa using hx.2 1)
  obtain ⟨n, x, y, hy, hsum⟩ := FPFSocle.exists_one_eq_sum h79 Y (fun x hx => by
    have : x ∈ c := hx
    rwa [hc, Submodule.mem_bot] at this)
  have hfin : ∀ s : Finset (Fin n), IsEssential
      (s.inf fun k => Submodule.comap (LinearMap.toSpanSingleton S S (x k)) (T ⊔ Y)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using isEssential_top
    | insert k s _ ih => rw [Finset.inf_insert]; exact essential_inf (essential_comap _ hess) ih
  refine (hfin Finset.univ).mono fun r hr => ?_
  have hr' : ∀ k, r * x k ∈ T ⊔ Y := fun k =>
    (Finset.inf_le (f := fun k => Submodule.comap (LinearMap.toSpanSingleton S S (x k)) (T ⊔ Y))
      (Finset.mem_univ k)) hr
  have : r = ∑ k, r * x k * y k := by
    calc r = r * ∑ k, x k * y k := by rw [hsum, mul_one]
      _ = _ := by rw [Finset.mul_sum]; simp only [mul_assoc]
  rw [this]
  refine T.sum_mem fun k _ => ?_
  obtain ⟨t, ht, v, hv, htv⟩ := Submodule.mem_sup.mp (hr' k)
  rw [← htv, add_mul, hy k v hv, add_zero]
  exact T.mul_mem_right _ ht

end TestModules

section NiceIdeals

/-! ## Nice ideals in left FPF, right Noetherian rings

`S` is left FPF and right Noetherian.  Such a ring is left Goldie (`Hyp.P_86_left`) and its prime
radical is its left singular ideal (`Hyp.mem_primeRadical_iff`).

A two-sided ideal `F ≠ 0` is **nice** (`IsNice`) if all its nonzero two-sided subideals have the
same left annihilator and are essential in `F` as left ideals.  Every nonzero two-sided ideal
contains a nice one (`Hyp.exists_nice`).  For nice `F` the ideal `lAnn F` is prime, `S ⧸ lAnn F`
is left Goldie, `F` is nonsingular over `S ⧸ lAnn F`, and denominators regular modulo `lAnn F`
can be chosen uniformly (`IsNice.exists_mul_le`).

If a proper two-sided ideal `P` contains `rAnn F`, then `F ⧸ F P` is not torsion modulo `P`
(`IsNice.not_torsion`).  If moreover `S ⧸ P` is simple, it acts faithfully on a finite tuple of
`F ⧸ F P` (`IsNice.exists_tuple`).  Hence `rAnn F` is a maximal two-sided ideal whenever `F` lies
in the prime radical (`IsNice.isCoatom_rAnn`).

Torsion modulo `P` is expressed by `EssMod P E` (the left ideal `E` contains `P` and is essential
modulo `P`) and the submodule `torsionMod P K`.
-/

open MulOpposite NilRank

/-! ### Essential left ideals modulo a two-sided ideal -/

section EssMod

variable {R : Type u} [Ring R] {P E : Ideal R} {M : Type*} [AddCommGroup M] [Module R M]

/-- `E` contains `P` and is essential modulo `P`, as a left ideal. -/
def EssMod (P E : Ideal R) : Prop :=
  P ≤ E ∧ ∀ Y : Ideal R, ¬ Y ≤ P → ¬ Y ⊓ E ≤ P

theorem essMod_top (P : Ideal R) : EssMod P ⊤ := ⟨le_top, fun Y hY => by rwa [inf_top_eq]⟩

theorem EssMod.mono {E' : Ideal R} (h : EssMod P E) (hle : E ≤ E') : EssMod P E' :=
  ⟨h.1.trans hle, fun Y hY hc => h.2 Y hY ((inf_le_inf_left Y hle).trans hc)⟩

theorem EssMod.inf {E' : Ideal R} (h : EssMod P E) (h' : EssMod P E') : EssMod P (E ⊓ E') :=
  ⟨le_inf h.1 h'.1, fun Y hY => by rw [← inf_assoc]; exact h'.2 _ (h.2 Y hY)⟩

theorem EssMod.comap [P.IsTwoSided] (h : EssMod P E) (r : R) :
    EssMod P (Submodule.comap (LinearMap.toSpanSingleton R R r) E) := by
  refine ⟨fun p hp => h.1 (P.mul_mem_right r hp), fun Y hY hcon => ?_⟩
  by_cases hYr : ∀ y ∈ Y, y * r ∈ P
  · exact hY fun y hy => hcon ⟨hy, h.1 (hYr y hy)⟩
  · refine h.2 (Submodule.map (LinearMap.toSpanSingleton R R r) Y) (fun hle => hYr
      fun y hy => hle ⟨y, hy, rfl⟩) ?_
    rintro z ⟨⟨y, hy, rfl⟩, hzA⟩
    exact P.mul_mem_right r (hcon ⟨hy, hzA⟩)

/-- The elements of `M` multiplied into `K` by a left ideal essential modulo `P`. -/
def torsionMod (P : Ideal R) [P.IsTwoSided] (K : Submodule R M) : Submodule R M where
  carrier := {x | EssMod P (K.comap (LinearMap.toSpanSingleton R M x))}
  zero_mem' := (essMod_top P).mono fun e _ => by simp
  add_mem' := fun {x y} hx hy => (EssMod.inf hx hy).mono fun e he => by
    change e • (x + y) ∈ K
    rw [smul_add]
    exact K.add_mem he.1 he.2
  smul_mem' := fun r x hx => (EssMod.comap hx r).mono fun e he => by
    change e • r • x ∈ K
    rw [smul_smul]
    exact he

/-- Modulo a prime ideal with left Goldie quotient, an essential left ideal contains a regular
element. -/
theorem EssMod.exists_isRegMod [P.IsTwoSided] (hP : Lenagan.IsPrimeTS P) (hG : P_86.left (R ⧸ P))
    (hE : EssMod P E) : ∃ c ∈ E, IsRegMod P c := by
  let mk := Ideal.Quotient.mk P
  have hsemi : ∀ a : R ⧸ P, (∀ r, a * r * a = 0) → a = 0 := by
    intro a ha
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine Ideal.Quotient.eq_zero_iff_mem.mpr ((hP x x fun r => ?_).elim id id)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (by rw [map_mul, map_mul]; exact ha (mk r))
  have hess : IsEssential (Ideal.map mk E) := by
    intro K hK hbot
    refine hE.2 (Ideal.comap mk K) (fun hle => hK ((Submodule.eq_bot_iff _).mpr fun q hq => ?_))
      fun y hy => ?_
    · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective q
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle hq)
    · have hmem : mk y ∈ Ideal.map mk E ⊓ K := ⟨Ideal.mem_map_of_mem mk hy.2, hy.1⟩
      rw [hbot] at hmem
      exact Ideal.Quotient.eq_zero_iff_mem.mp hmem
  obtain ⟨a, haE, hareg⟩ := Goldie.exists_mem_nonZeroDivisors_of_isEssential hsemi
    (Goldie.isLeftNonsingular_of_semiprime hsemi hG.2) hG.1 hess
  obtain ⟨x, hx, rfl⟩ :=
    (Ideal.mem_map_iff_of_surjective mk Ideal.Quotient.mk_surjective).mp haE
  exact ⟨x, hx, isRegMod_iff.mpr hareg⟩

/-- When `R ⧸ P` has finite left uniform dimension, a left ideal containing `P` and an element
regular modulo `P` is essential modulo `P`. -/
theorem essMod_of_isRegMod [P.IsTwoSided] (hdim : P_85.left (R ⧸ P)) (hPE : P ≤ E) {c : R}
    (hcE : c ∈ E) (hc : IsRegMod P c) : EssMod P E := by
  let mk := Ideal.Quotient.mk P
  refine ⟨hPE, fun Y hY hcon => hY fun y hy => ?_⟩
  by_contra hyP
  refine Goldie.isEssential_range_mulRight hdim (a := mk c) (isRegMod_iff.mp hc).2
    (Ideal.span {mk y}) (fun h0 => hyP ?_) ((Submodule.eq_bot_iff _).mpr ?_)
  · exact Ideal.Quotient.eq_zero_iff_mem.mp (Ideal.span_singleton_eq_bot.mp h0)
  · rintro q ⟨⟨v, hv⟩, hq⟩
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hq
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective v
    rw [LinearMap.mulRight_apply, ← map_mul, ← map_mul] at hv
    have hmem : r * y - v * c ∈ P := Ideal.Quotient.eq.mp hv.symm
    have hE : r * y ∈ E := (E.sub_mem_iff_left (E.mul_mem_left v hcE)).mp (hPE hmem)
    rw [← map_mul]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hcon ⟨Y.mul_mem_left r hy, hE⟩)

end EssMod

variable {S : Type u} [Ring S]

/-! ### Annihilators and nice ideals -/

/-- The right annihilator of a two-sided ideal, as a two-sided ideal. -/
abbrev rAnn (F : Ideal S) [F.IsTwoSided] : TwoSidedIdeal S :=
  TwoSidedIdeal.mk' {x | ∀ f ∈ F, f * x = 0} (by simp)
    (fun ha hb f hf => by rw [mul_add, ha f hf, hb f hf, add_zero])
    (fun ha f hf => by rw [mul_neg, ha f hf, neg_zero])
    (fun {x y} hy f hf => by rw [← mul_assoc]; exact hy _ (Ideal.mul_mem_right x F hf))
    (fun {x y} hx f hf => by rw [← mul_assoc, hx f hf, zero_mul])

/-- The left annihilator of an ideal. -/
abbrev lAnn (F : Ideal S) : Ideal S := leftAnnihilator (F : Set S)

instance (F : Ideal S) [F.IsTwoSided] : (lAnn F).IsTwoSided :=
  FPFNoeth.isTwoSided_leftAnnihilator F

/-- A nonzero two-sided ideal all of whose nonzero two-sided subideals have the same left
annihilator and are essential in it. -/
structure IsNice (F : Ideal S) : Prop where
  two : F.IsTwoSided
  ne_bot : F ≠ ⊥
  ann : ∀ K : Ideal S, K.IsTwoSided → K ≠ ⊥ → K ≤ F → lAnn K = lAnn F
  ess : ∀ K : Ideal S, K.IsTwoSided → K ≠ ⊥ → K ≤ F → IsEssentialIn K F

/-- The standing hypotheses: right Noetherian and left FPF. -/
structure Hyp (S : Type u) [Ring S] : Prop where
  noeth : P_64.right S
  fpf : P_79.{u}.left S

/-- In a right Noetherian ring a two-sided ideal is finitely generated as a right ideal. -/
theorem Hyp.exists_right_generators (h : Hyp S) (G : Ideal S) [G.IsTwoSided] :
    ∃ s : Finset S, (∀ z ∈ s, z ∈ G) ∧
      ∀ A : AddSubgroup S, (∀ z ∈ s, ∀ t, z * t ∈ A) → ∀ g ∈ G, g ∈ A := by
  classical
  have : IsNoetherianRing Sᵐᵒᵖ := h.noeth
  let G' : Ideal Sᵐᵒᵖ :=
    { carrier := {x | unop x ∈ G}
      add_mem' := fun ha hb => G.add_mem ha hb
      zero_mem' := G.zero_mem
      smul_mem' := fun c x hx => G.mul_mem_right (unop c) hx }
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian G'
  have hsG : ∀ x ∈ s, x ∈ G' := fun x hx => hs ▸ Submodule.subset_span hx
  refine ⟨s.image unop, fun z hz => ?_, fun A hA g hg => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hsG x hx
  · have hg' : op g ∈ Submodule.span Sᵐᵒᵖ (s : Set Sᵐᵒᵖ) := hs ▸ (show op g ∈ G' from hg)
    have key : ∀ y ∈ Submodule.span Sᵐᵒᵖ (s : Set Sᵐᵒᵖ), ∀ t, unop y * t ∈ A := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem x hx => exact hA _ (Finset.mem_image_of_mem _ hx)
      | zero => simp
      | add x y _ _ hx hy =>
        intro t
        rw [unop_add, add_mul]
        exact A.add_mem (hx t) (hy t)
      | smul c x _ hx =>
        intro t
        rw [smul_eq_mul, unop_mul, mul_assoc]
        exact hx _
    simpa using key _ hg' 1

/-- A right Noetherian left FPF ring is left Goldie. -/
theorem Hyp.P_86_left (h : Hyp S) : P_86.left S := by
  have h88 : P_88.right S := by
    have := Goldie.wellFoundedGT_submodule_of_isNoetherianRing (R := Sᵐᵒᵖ) h.noeth
    change WellFoundedGT {I : Ideal Sᵐᵒᵖ // I.IsPrincipal}
    infer_instance
  have h85 : P_85.left S := T_102271 ⟨h.fpf, h88⟩
  exact ⟨h85, wellFoundedGT_leftAnnihilatorPoset (P_89_left_of_noetherian_of_finDim ⟨h.noeth, h85⟩)⟩

/-- The prime radical of a right Noetherian left FPF ring is its left singular ideal. -/
theorem Hyp.mem_primeRadical_iff (h : Hyp S) {x : S} :
    x ∈ primeRadical S ↔ IsEssential (leftAnnihilator {x}) := by
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨k, hk⟩ := FisherNil.isNilpotent_of_goldie h.P_86_left (primeRadical S).asIdeal
      fun y hy => isNilpotent_of_mem_primeRadical (TwoSidedIdeal.mem_asIdeal.mp hy)
    rw [Ideal.zero_eq_bot] at hk
    exact FPFNoeth.isEssential_of_mem h.fpf hk (TwoSidedIdeal.mem_asIdeal.mpr hx)
  · exact HullSemisimpleRep.singularIdeal_le_primeRadical h.P_86_left (mem_singularIdeal.mpr hx)

/-- Every nonzero two-sided ideal contains a nice ideal. -/
theorem Hyp.exists_nice (h : Hyp S) (G : Ideal S) [G.IsTwoSided] (hG : G ≠ ⊥) :
    ∃ F ≤ G, IsNice F := by
  classical
  obtain ⟨hdim, hacc⟩ := h.P_86_left
  have hfin : ∀ K : Ideal S, udimIn K ≠ ⊤ := fun K =>
    ne_top_of_le_ne_top (udim_ne_top hdim) (udimIn_le_udim K)
  have hex : ∃ n : ℕ, ∃ F : Ideal S, F.IsTwoSided ∧ F ≠ ⊥ ∧ F ≤ G ∧ udimIn F = n :=
    ⟨_, G, inferInstance, hG, le_rfl, (ENat.natCast_toNat (hfin G)).symm⟩
  obtain ⟨M, ⟨F, hF2, hF0, hFG, hFn, hFM⟩, hmax⟩ := hacc.has_min
    {J | ∃ F : Ideal S, F.IsTwoSided ∧ F ≠ ⊥ ∧ F ≤ G ∧ udimIn F = (Nat.find hex : ℕ∞) ∧
      J.val = lAnn F} (by
      obtain ⟨F, h2, h0, hle, hn⟩ := Nat.find_spec hex
      exact ⟨⟨lAnn F, _, rfl⟩, F, h2, h0, hle, hn, rfl⟩)
  have hmin : ∀ K : Ideal S, K.IsTwoSided → K ≠ ⊥ → K ≤ F → udimIn F ≤ udimIn K := by
    intro K hK2 hK0 hKF
    rw [hFn, ← ENat.natCast_toNat (hfin K)]
    exact ENat.natCast_le_natCast.mpr (Nat.find_min' hex
      ⟨K, hK2, hK0, hKF.trans hFG, (ENat.natCast_toNat (hfin K)).symm⟩)
  refine ⟨F, hFG, hF2, hF0, fun K hK2 hK0 hKF => ?_, fun K hK2 hK0 hKF =>
    isEssentialIn_of_udimIn_le hdim hKF (hmin K hK2 hK0 hKF)⟩
  have hle : lAnn F ≤ lAnn K := leftAnnihilator_antitone hKF
  have hKn : udimIn K = (Nat.find hex : ℕ∞) :=
    le_antisymm (hFn ▸ udimIn_mono hKF) (hFn ▸ hmin K hK2 hK0 hKF)
  by_contra hne
  have hlt : lAnn F < lAnn K := lt_of_le_of_ne hle (Ne.symm hne)
  refine hmax ⟨lAnn K, _, rfl⟩ ⟨K, hK2, hK0, hKF.trans hFG, hKn, rfl⟩ ?_
  change M.val < lAnn K
  rwa [hFM]

/-! ### The prime ideal of a nice ideal -/

variable {F : Ideal S}

theorem IsNice.lAnn_ne_top (hF : IsNice F) : lAnn F ≠ ⊤ := fun htop =>
  hF.ne_bot <| (Submodule.eq_bot_iff _).mpr fun x hx => by
    have h1 : (1 : S) ∈ lAnn F := htop ▸ Submodule.mem_top
    simpa using h1 x hx

/-- The left annihilator of a nice ideal is a prime ideal. -/
theorem IsNice.prime_lAnn (hF : IsNice F) [(lAnn F).IsTwoSided] :
    Lenagan.IsPrimeTS (lAnn F) := by
  have := hF.two
  intro a b hab
  refine or_iff_not_imp_right.mpr fun hb => ?_
  let X : Set S := {x | ∃ f ∈ F, x = b * f}
  have h2 : (Ideal.span X).IsTwoSided := Lenagan.isTwoSided_span fun g ⟨f, hf, hg⟩ r =>
    ⟨f * r, F.mul_mem_right r hf, by rw [hg, mul_assoc]⟩
  have h0 : Ideal.span X ≠ ⊥ := fun h => hb fun f hf =>
    (Submodule.mem_bot S).mp (h ▸ Ideal.subset_span ⟨f, hf, rfl⟩)
  have hle : Ideal.span X ≤ F := Ideal.span_le.mpr fun x ⟨f, hf, hx⟩ => hx ▸ F.mul_mem_left b hf
  rw [← hF.ann _ h2 h0 hle]
  intro k hk
  have key : ∀ y ∈ Ideal.span X, ∀ r, a * r * y = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, hf, rfl⟩ := hx
      intro r
      rw [← mul_assoc]
      exact hab r f hf
    | zero => simp
    | add x y _ _ hx hy => intro r; rw [mul_add, hx, hy, add_zero]
    | smul c x _ hx =>
      intro r
      rw [smul_eq_mul, ← mul_assoc, mul_assoc a]
      exact hx _
  simpa using key k hk 1

/-- `F` is nonsingular over `S ⧸ lAnn F`: an element of `F` killed by a left ideal which is
essential modulo `lAnn F` is zero. -/
theorem IsNice.eq_zero_of_essential (h : Hyp S) (hF : IsNice F) {x : S} (hx : x ∈ F)
    {E : Ideal S} (hle : lAnn F ≤ E)
    (hE : ∀ Y : Ideal S, ¬ Y ≤ lAnn F → ¬ Y ⊓ E ≤ lAnn F) (h0 : ∀ e ∈ E, e * x = 0) :
    x = 0 := by
  have := hF.two
  -- The torsion elements of `F` form a two-sided ideal `Z`.
  let Z : Ideal S := F ⊓ torsionMod (lAnn F) ⊥
  have hZ2 : Z.IsTwoSided := ⟨fun {y} t hy => ⟨F.mul_mem_right t hy.1, hy.2.mono fun e he => by
    change e * (y * t) = 0
    rw [← mul_assoc, show e * y = 0 from he, zero_mul]⟩⟩
  have hxZ : x ∈ Z := ⟨hx, EssMod.mono ⟨hle, hE⟩ h0⟩
  by_contra hx0
  have hZ0 : Z ≠ ⊥ := fun hbot => hx0 ((Submodule.mem_bot S).mp (hbot ▸ hxZ))
  have hZF : Z ≤ F := fun _ hy => hy.1
  obtain ⟨s, hsZ, hgen⟩ := h.exists_right_generators Z
  -- A single essential ideal kills all the generators of `Z`, hence `Z`.
  have huni : ∀ t : Finset S, (∀ z ∈ t, z ∈ Z) → ∃ A, EssMod (lAnn F) A ∧ ∀ z ∈ t, ∀ e ∈ A, e * z = 0 := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => exact fun _ => ⟨⊤, essMod_top _, by simp⟩
    | insert z t _ ih =>
      intro ht
      obtain ⟨A, hA, hA0⟩ := ih fun w hw => ht w (Finset.mem_insert_of_mem hw)
      refine ⟨A ⊓ _, hA.inf (ht z (Finset.mem_insert_self z t)).2, fun w hw e he => ?_⟩
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact he.2
      · exact hA0 w hw e he.1
  obtain ⟨A, hA, hA0⟩ := huni s hsZ
  have hAP : A ≤ lAnn F := by
    rw [← hF.ann Z hZ2 hZ0 hZF]
    intro e he z hz
    exact hgen (AddMonoidHom.mulLeft e).ker (fun w hw t => by
      change e * (w * t) = 0
      rw [← mul_assoc, hA0 w hw e he, zero_mul]) z hz
  refine hA.2 ⊤ (fun htop' => hF.lAnn_ne_top (top_le_iff.mp htop')) ?_
  rwa [top_inf_eq]

/-- `S ⧸ lAnn F` is left Goldie. -/
theorem IsNice.P_86_left_quotient (h : Hyp S) (hF : IsNice F) [(lAnn F).IsTwoSided] :
    P_86.left (S ⧸ lAnn F) := by
  have := hF.two
  obtain ⟨hdim, hacc⟩ := h.P_86_left
  refine ⟨?_, ?_⟩
  · -- `S ⧸ lAnn F` embeds in a finite power of `S`.
    obtain ⟨s, hsF, hgen⟩ := h.exists_right_generators F
    let g : S →ₗ[S] (s → S) := LinearMap.pi fun z => LinearMap.toSpanSingleton S S z.val
    have hker : LinearMap.ker g = lAnn F := by
      ext x
      refine ⟨fun hx f hf => ?_, fun hx => funext fun z => hx _ (hsF _ z.property)⟩
      refine hgen (AddMonoidHom.mulLeft x).ker (fun z hz t => ?_) f hf
      change x * (z * t) = 0
      have hxz : x * z = 0 := congrFun (LinearMap.mem_ker.mp hx) ⟨z, hz⟩
      rw [← mul_assoc, hxz, zero_mul]
    let j : (S ⧸ lAnn F) →ₗ[S] (Fin s.card → S) :=
      (LinearEquiv.funCongrLeft S S s.equivFin.symm).toLinearMap.comp
        (Submodule.liftQ (lAnn F) g hker.ge)
    have hj : Function.Injective j :=
      (LinearEquiv.funCongrLeft S S s.equivFin.symm).injective.comp
        (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot (lAnn F) g hker.ge hker.le))
    have hq : HasFiniteUniformDimension S (S ⧸ lAnn F) := by
      have hpi : HasFiniteUniformDimension S (Fin s.card → S) :=
        hasFiniteUniformDimension_pi_fin hdim _
      by_contra hc
      exact udim_ne_top hpi (top_le_iff.mp (udim_eq_top_iff.mpr hc ▸ udim_le_of_injective hj))
    rintro ⟨f, hne, hind⟩
    refine hq ⟨fun n => (f n).restrictScalars S, fun n hn => hne n ?_, fun n => ?_⟩
    · exact Submodule.restrictScalars_injective S _ _ (by rwa [Submodule.restrictScalars_bot])
    · have hsup : (⨆ (i) (_ : i ≠ n), (f i).restrictScalars S) =
          (⨆ (i) (_ : i ≠ n), f i).restrictScalars S := by
        apply le_antisymm
        · exact iSup₂_le fun i hi => le_iSup₂ (f := fun i (_ : i ≠ n) => f i) i hi
        · intro x hx
          rw [Submodule.restrictScalars_mem, iSup_subtype'] at hx
          rw [iSup_subtype']
          induction hx using Submodule.iSup_induction' with
          | mem i y hy =>
            exact Submodule.mem_iSup_of_mem (p := fun i : {i // i ≠ n} =>
              (f i.val).restrictScalars S) i hy
          | zero => exact zero_mem _
          | add a b _ _ ha hb => exact add_mem ha hb
      change Disjoint ((f n).restrictScalars S) (⨆ (i) (_ : i ≠ n), (f i).restrictScalars S)
      rw [hsup, Submodule.disjoint_def]
      exact fun x hx hx' => Submodule.disjoint_def.mp (hind n) x hx hx'
  · -- A left annihilator of `S ⧸ lAnn F` pulls back to a left annihilator of `S`.
    let mk := Ideal.Quotient.mk (lAnn F)
    have hcomap : ∀ X : Set (S ⧸ lAnn F), Ideal.comap mk (leftAnnihilator X) =
        leftAnnihilator {y : S | ∃ t f, mk t ∈ X ∧ f ∈ F ∧ y = t * f} := by
      intro X
      ext r
      constructor
      · rintro hr _ ⟨t, f, ht, hf, rfl⟩
        have h1 : mk (r * t) = 0 := by rw [map_mul]; exact hr _ ht
        rw [← mul_assoc]
        exact Ideal.Quotient.eq_zero_iff_mem.mp h1 f hf
      · intro hr q hq
        obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective q
        rw [← map_mul]
        refine Ideal.Quotient.eq_zero_iff_mem.mpr fun f hf => ?_
        rw [mul_assoc]
        exact hr _ ⟨t, f, hq, hf, rfl⟩
    have := hacc
    let φ : {I : Ideal (S ⧸ lAnn F) // ∃ X, I = leftAnnihilator X} →
        {I : Ideal S // ∃ X, I = leftAnnihilator X} := fun I =>
      ⟨Ideal.comap mk I.val, by
        obtain ⟨X, hX⟩ := I.property
        exact ⟨_, by rw [hX]; exact hcomap X⟩⟩
    have hφ : StrictMono φ := Monotone.strictMono_of_injective
      (fun I J hIJ => Ideal.comap_mono hIJ)
      (fun I J hIJ => Subtype.ext (Ideal.comap_injective_of_surjective mk
        Ideal.Quotient.mk_surjective (congrArg Subtype.val hIJ)))
    exact hφ.wellFoundedGT

/-- **Uniform denominators**: let `G` be a two-sided ideal killed by `lAnn F` which is torsion
modulo `K` with respect to the elements regular modulo `lAnn F`.  Then a single such element `c`
satisfies `c S G ⊆ K`. -/
theorem IsNice.exists_mul_le (h : Hyp S) (hF : IsNice F) {K G : Ideal S} [K.IsTwoSided]
    [G.IsTwoSided] (hG : ∀ p ∈ lAnn F, ∀ g ∈ G, p * g = 0)
    (hKG : ∀ g ∈ G, ∃ c, IsRegMod (lAnn F) c ∧ c * g ∈ K) :
    ∃ c, IsRegMod (lAnn F) c ∧ ∀ g ∈ G, ∀ s, c * s * g ∈ K := by
  have := hF.two
  have hgol := hF.P_86_left_quotient h
  obtain ⟨s, hsG, hgen⟩ := h.exists_right_generators G
  have hinf : ∀ t : Finset S, (∀ z ∈ t, z ∈ G) → EssMod (lAnn F)
      (t.inf fun z => Submodule.comap (LinearMap.toSpanSingleton S S z) K) := by
    classical
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.inf_empty]; exact essMod_top _
    | insert z t _ ih =>
      intro ht
      rw [Finset.inf_insert]
      have hz := ht z (Finset.mem_insert_self z t)
      obtain ⟨c, hc, hcz⟩ := hKG z hz
      exact (essMod_of_isRegMod hgol.1 (fun p hp => by
        change p * z ∈ K
        rw [hG p hp z hz]
        exact K.zero_mem) (c := c) hcz hc).inf (ih fun w hw => ht w (Finset.mem_insert_of_mem hw))
  obtain ⟨c, hcE, hc⟩ := (hinf s hsG).exists_isRegMod hF.prime_lAnn hgol
  have hcz : ∀ z ∈ s, c * z ∈ K := fun z hz =>
    Finset.inf_le (f := fun z => Submodule.comap (LinearMap.toSpanSingleton S S z) K) hz hcE
  have hcG : ∀ g ∈ G, c * g ∈ K :=
    hgen (K.toAddSubgroup.comap (AddMonoidHom.mulLeft c)) fun z hz t => by
      change c * (z * t) ∈ K
      rw [← mul_assoc]
      exact K.mul_mem_right t (hcz z hz)
  refine ⟨c, hc, fun g hg t => ?_⟩
  rw [mul_assoc]
  exact hcG _ (G.mul_mem_left t hg)

/-! ### Torsion modulo `F P` -/

/-- An element of `F P` is a combination of right generators of `F` with coefficients in `P`. -/
private theorem exists_sum_of_mem_mul {s : Finset S} {P : Ideal S}
    [P.IsTwoSided] (hgen : ∀ A : AddSubgroup S, (∀ z ∈ s, ∀ t, z * t ∈ A) → ∀ g ∈ F, g ∈ A)
    {x : S} (hx : x ∈ F * P) :
    ∃ q : Fin s.card → S, (∀ j, q j ∈ P) ∧ x = ∑ j, (s.equivFin.symm j).val * q j := by
  classical
  let A : AddSubgroup S :=
    { carrier := {x | ∃ q : Fin s.card → S, (∀ j, q j ∈ P) ∧
        x = ∑ j, (s.equivFin.symm j).val * q j}
      zero_mem' := ⟨0, fun _ => P.zero_mem, by simp⟩
      add_mem' := by
        rintro _ _ ⟨q, hq, rfl⟩ ⟨q', hq', rfl⟩
        exact ⟨q + q', fun j => P.add_mem (hq j) (hq' j), by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨q, hq, rfl⟩
        exact ⟨-q, fun j => P.neg_mem (hq j), by simp⟩ }
  refine Submodule.mul_induction_on (C := fun x => x ∈ A) hx (fun f hf p hp => ?_)
    fun x y hx hy => A.add_mem hx hy
  refine hgen (A.comap (AddMonoidHom.mulRight p)) (fun z hz t => ?_) f hf
  refine ⟨Pi.single (s.equivFin ⟨z, hz⟩) (t * p), fun j => ?_, ?_⟩
  · by_cases hj : j = s.equivFin ⟨z, hz⟩
    · subst hj; simpa using P.mul_mem_left t hp
    · simp [hj]
  · simp [Pi.single_apply, mul_assoc]

/-- If a proper two-sided ideal `P` contains the right annihilator of the nice ideal `F`, then
`F ⧸ F P` is not a torsion module for the elements regular modulo `P`. -/
theorem IsNice.not_torsion (h : Hyp S) (hF : IsNice F) [F.IsTwoSided] (P : Ideal S)
    [P.IsTwoSided] (hP1 : P ≠ ⊤) (hPF : ∀ x ∈ rAnn F, x ∈ P) :
    ∃ x ∈ F, ∀ c, IsRegMod P c → x * c ∉ F * P := by
  classical
  by_contra! hcon
  obtain ⟨s, hsF, hgen⟩ := h.exists_right_generators F
  -- `g D = 0` for the row `g` of generators and a matrix `D`, regular modulo `P`.
  let g : Fin s.card → S := fun j => (s.equivFin.symm j).val
  have hgF : ∀ j, g j ∈ F := fun j => hsF _ (s.equivFin.symm j).property
  choose c hc hgc using fun j => hcon (g j) (hgF j)
  choose q hq hgq using fun j => exists_sum_of_mem_mul hgen (hgc j)
  let φ : (Fin s.card → F) →ₗ[S] (Fin s.card → S) :=
    { toFun := fun x i => (x i).val * c i - ∑ j, (x j).val * q i j
      map_add' := fun x y => funext fun i => by
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r x => funext fun i => by
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_eq_mul, mul_assoc, Finset.mul_sum,
          mul_sub, RingHom.id_apply] }
  have hφ : ∀ x i, φ x i = (x i).val * c i - ∑ j, (x j).val * q i j := fun _ _ => rfl
  -- The trace of the cokernel of `D` lies in `P`.
  obtain ⟨I, hI2, hI0, hIL⟩ := exists_ideal_le_of_relations h.fpf (LinearMap.range φ)
    P.toTwoSided (fun h1 => hP1 ((Ideal.eq_top_iff_one P).mpr (Ideal.mem_toTwoSided.mp h1)))
    (fun p hp i => by
      rw [Ideal.mem_toTwoSided]
      refine (hc i).1 _ ?_
      have hmem : c i * p i - ∑ k, q k i * p k ∈ P := by
        refine hPF _ ((TwoSidedIdeal.mem_mk' ..).mpr fun f hf => ?_)
        have h0 := hp _ ⟨Pi.single i ⟨f, hf⟩, rfl⟩
        have hval : ∀ k, ((Pi.single i ⟨f, hf⟩ : Fin s.card → F) k).val =
            if k = i then f else 0 := fun k => by
          rw [Pi.single_apply]; split_ifs <;> rfl
        simp only [hφ, hval, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          sub_mul, Finset.sum_sub_distrib] at h0
        rw [mul_sub, Finset.mul_sum, ← mul_assoc]
        simpa only [mul_assoc] using h0
      exact (P.sub_mem_iff_left (P.sum_mem fun k _ => P.mul_mem_right _ (hq k i))).mp hmem)
  have hIF : I ≤ F := by
    intro x hx
    by_cases hs : Nonempty (Fin s.card)
    · obtain ⟨j⟩ := hs
      obtain ⟨y, hy⟩ := hIL (fun _ => x) fun _ => hx
      rw [← congrFun hy j, hφ]
      exact F.sub_mem (F.mul_mem_right _ (y j).property)
        (F.sum_mem fun k _ => F.mul_mem_right _ (y k).property)
    · refine (hF.ne_bot ((Submodule.eq_bot_iff _).mpr fun f hf => ?_)).elim
      exact hgen ⊥ (fun z hz => (hs ⟨s.equivFin ⟨z, hz⟩⟩).elim) f hf
  -- `D` is injective on `Fʰ`: its kernel is closed and its range has full uniform dimension.
  have hdim : HasFiniteUniformDimension S F := by
    by_contra hd
    exact udim_ne_top h.P_86_left.1 (top_le_iff.mp
      (udim_eq_top_iff.mpr hd ▸ udim_le_of_injective F.injective_subtype))
  have hdimI : HasFiniteUniformDimension S I := by
    by_contra hd
    exact udim_ne_top h.P_86_left.1 (top_le_iff.mp
      (udim_eq_top_iff.mpr hd ▸ udim_le_of_injective I.injective_subtype))
  have hdimpi := hasFiniteUniformDimension_pi_fin hdim s.card
  have hclosed : IsClosedSubmodule (LinearMap.ker φ) := by
    refine fun K hK => le_antisymm (fun x hx => LinearMap.mem_ker.mpr (funext fun i => ?_)) hK.le
    have hφF : φ x i ∈ F := F.sub_mem (F.mul_mem_right _ (x i).property)
      (F.sum_mem fun k _ => F.mul_mem_right _ (x k).property)
    refine hF.eq_zero_of_essential h hφF
      (E := (LinearMap.ker φ).comap (LinearMap.toSpanSingleton S _ x)) (fun p hp => ?_)
      (fun Y hY hYE => ?_) fun e he => ?_
    · have : p • x = 0 := funext fun k => Subtype.ext (hp _ (x k).property)
      change p • x ∈ LinearMap.ker φ
      rw [this]
      exact zero_mem _
    · by_cases hYx : ∀ y ∈ Y, y • x = 0
      · refine hY fun y hy => hYE ⟨hy, ?_⟩
        change y • x ∈ LinearMap.ker φ
        rw [hYx y hy]
        exact zero_mem _
      · push Not at hYx
        obtain ⟨y, hy, hyx⟩ := hYx
        obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp (hK.2 (Submodule.span S {y • x})
          ((Submodule.span_singleton_le_iff_mem _ _).mpr (K.smul_mem y hx))
          (by rwa [Ne, Submodule.span_singleton_eq_bot]))
        obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz.2
        rw [smul_smul] at hz hz0
        have hP0 : r * y ∈ lAnn F := hYE ⟨Y.mul_mem_left r hy, hz.1⟩
        exact hz0 (funext fun k => Subtype.ext (hP0 _ (x k).property))
    · have h0 : e • φ x = 0 := by rw [← map_smul]; exact he
      exact congrFun h0 i
  have hle : udim S (Fin s.card → F) ≤ udim S ((Fin s.card → F) ⧸ LinearMap.ker φ) := by
    let ψ : (Fin s.card → I) →ₗ[S] LinearMap.range φ :=
      { toFun := fun x => ⟨fun i => (x i).val, hIL _ fun i => (x i).property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hψ : Function.Injective ψ := fun x y hxy => funext fun i =>
      Subtype.ext (congrFun (congrArg Subtype.val hxy) i)
    calc udim S (Fin s.card → F) = udim S (Fin s.card → I) := by
          rw [udim_pi_fin hdim, udim_pi_fin hdimI, ← udimIn_eq_udim_coe, ← udimIn_eq_udim_coe,
            udimIn_eq_of_isEssentialIn h.P_86_left.1 (hF.ess I hI2 hI0 hIF)]
      _ ≤ udim S (LinearMap.range φ) := udim_le_of_injective hψ
      _ = _ := (udim_congr φ.quotKerEquivRange).symm
  have hker : LinearMap.ker φ = ⊥ := by
    rw [← udimIn_eq_zero_iff]
    have hadd := udim_eq_udimIn_add_udim_quotient hdimpi hclosed
    have hfin : udim S ((Fin s.card → F) ⧸ LinearMap.ker φ) ≠ ⊤ :=
      ne_top_of_le_ne_top (udim_ne_top hdimpi) (hadd ▸ le_add_self)
    rw [hadd] at hle
    refine nonpos_iff_eq_zero.mp ((ENat.add_le_add_iff_right hfin).mp ?_)
    rwa [zero_add]
  -- But the row `g` is in the kernel.
  have hg0 : (fun j => (⟨g j, hgF j⟩ : F)) = 0 := by
    rw [← Submodule.mem_bot S, ← hker]
    exact LinearMap.mem_ker.mpr (funext fun i => sub_eq_zero.mpr (hgq i))
  refine hF.ne_bot ((Submodule.eq_bot_iff _).mpr fun f hf => ?_)
  refine hgen ⊥ (fun z hz t => ?_) f hf
  have hz0 : z = 0 := by
    simpa [g] using congrArg Subtype.val (congrFun hg0 (s.equivFin ⟨z, hz⟩))
  rw [hz0, zero_mul]
  exact zero_mem _

/-! ### A finite tuple faithful over a simple quotient -/

/-- An ideal between `P` and `R`, where `R ⧸ P` is simple. -/
theorem le_or_eq_top_of_isSimpleRing {P : Ideal S} [P.IsTwoSided] (hP : IsSimpleRing (S ⧸ P))
    {G : Ideal S} [G.IsTwoSided] (hPG : P ≤ G) : G ≤ P ∨ G = ⊤ := by
  let mk := Ideal.Quotient.mk P
  have hmk := Ideal.Quotient.mk_surjective (I := P)
  have hmap : (G.map mk).IsTwoSided := ⟨fun {x} y hx => by
    obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective mk hmk).mp hx
    obtain ⟨b, rfl⟩ := hmk y
    rw [← map_mul]
    exact Ideal.mem_map_of_mem mk (G.mul_mem_right b ha)⟩
  have hcomap : (G.map mk).comap mk = G := by
    rw [Ideal.comap_map_of_surjective _ hmk, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.mpr hPG]
  rcases (isSimpleRing_iff_isTwoSided_imp.mp hP).2 _ hmap with h | h
  · rw [h, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at hcomap
    exact Or.inl hcomap.ge
  · rw [h, Ideal.comap_top] at hcomap
    exact Or.inr hcomap.symm

/-- A two-sided ideal with no two-sided ideal strictly between it and the ring is prime. -/
theorem isPrimeTS_of_le_or_eq_top {R : Type u} [Ring R] {P : Ideal R} [P.IsTwoSided]
    (hsimp : ∀ G : Ideal R, G.IsTwoSided → P ≤ G → G ≤ P ∨ G = ⊤) : Lenagan.IsPrimeTS P := by
  intro a b hab
  let G : Ideal R :=
    { carrier := {x | ∀ r, x * r * b ∈ P}
      zero_mem' := fun r => by simp
      add_mem' := fun hx hy r => by rw [add_mul, add_mul]; exact P.add_mem (hx r) (hy r)
      smul_mem' := fun s x hx r => by
        rw [smul_eq_mul, mul_assoc, mul_assoc, ← mul_assoc x]
        exact P.mul_mem_left s (hx r) }
  have hG2 : G.IsTwoSided := ⟨fun {x} s hx r => by rw [mul_assoc x]; exact hx _⟩
  rcases hsimp G hG2 fun p hp r => P.mul_mem_right b (P.mul_mem_right r hp) with h | h
  · exact Or.inl (h hab)
  · have h1 : (1 : R) ∈ G := h ▸ Submodule.mem_top
    exact Or.inr (by simpa using h1 1)

/-- Let `R` be left Noetherian and `R ⧸ P` simple, and let `N` be a submodule killed by `P` which
is not torsion.  Then some finite tuple in `N` has annihilator inside `P`. -/
private theorem exists_tuple_aux {R M : Type u} [Ring R] [IsNoetherianRing R] [AddCommGroup M]
    [Module R M] (P : Ideal R) [P.IsTwoSided]
    (hsimp : ∀ G : Ideal R, G.IsTwoSided → P ≤ G → G ≤ P ∨ G = ⊤) (N : Submodule R M)
    (hPN : ∀ p ∈ P, ∀ m ∈ N, p • m = 0) {m₀ : M} (hm₀ : m₀ ∈ N)
    (h0 : ∀ c, IsRegMod P c → c • m₀ ≠ 0) :
    ∃ (k : ℕ) (f : Fin k → M), (∀ i, f i ∈ N) ∧ ∀ t, (∀ i, t • f i = 0) → t ∈ P := by
  have hprime := isPrimeTS_of_le_or_eq_top hsimp
  have hgol : P_86.left (R ⧸ P) := T_10 (isNoetherianRing_quotient' (N := P))
  -- `T` is the torsion submodule.
  let T : Submodule R M := torsionMod P ⊥
  have hT : ∀ {x : M}, x ∈ N → ∀ {c : R}, IsRegMod P c → c • x ∈ T → x ∈ T := by
    intro x hx c hc hcx
    obtain ⟨d, hd, hdreg⟩ := EssMod.exists_isRegMod hprime hgol hcx
    refine essMod_of_isRegMod hgol.1 (fun p hp => hPN p hp x hx) (c := d * c) ?_ (hdreg.mul hc)
    change (d * c) • x = 0
    rw [mul_smul]
    exact hd
  have hm₀T : m₀ ∉ T := fun hm => by
    obtain ⟨d, hd, hdreg⟩ := EssMod.exists_isRegMod hprime hgol hm
    exact h0 d hdreg hd
  obtain ⟨B, ⟨k, f, hfN, hBf⟩, hBmax⟩ := set_has_maximal_iff_noetherian.mpr
    (inferInstanceAs (IsNoetherian R R))
    {B : Ideal R | ∃ (k : ℕ) (f : Fin k → M), (∀ i, f i ∈ N) ∧
      ∀ t ∈ B, (∀ i, t • f i ∈ T) → t ∈ P}
    ⟨⊥, 0, Fin.elim0, fun i => i.elim0, fun t ht _ => by
      rw [(Submodule.mem_bot R).mp ht]; exact P.zero_mem⟩
  refine ⟨k, f, hfN, fun a ha => ?_⟩
  replace ha : ∀ i, a • f i ∈ T := fun i => ha i ▸ T.zero_mem
  by_contra haP
  -- Some `m ∈ N` has `a m` not torsion.
  obtain ⟨m, hmN, ham⟩ : ∃ m ∈ N, a • m ∉ T := by
    by_contra! hall
    let G : Ideal R :=
      { carrier := {x | ∀ m ∈ N, x • m ∈ T}
        zero_mem' := fun m _ => by rw [zero_smul]; exact T.zero_mem
        add_mem' := fun hx hy m hm => by rw [add_smul]; exact T.add_mem (hx m hm) (hy m hm)
        smul_mem' := fun s x hx m hm => by
          rw [smul_eq_mul, mul_smul]; exact T.smul_mem s (hx m hm) }
    have hG2 : G.IsTwoSided := ⟨fun {x} s hx m hm => by
      rw [mul_smul]; exact hx _ (N.smul_mem s hm)⟩
    rcases hsimp G hG2 fun p hp m hm => by rw [hPN p hp m hm]; exact T.zero_mem with h | h
    · exact haP (h hall)
    · have h1 : (1 : R) ∈ G := h ▸ Submodule.mem_top
      exact hm₀T (by simpa using h1 m₀ hm₀)
  have hamN : a • m ∈ N := N.smul_mem a hmN
  let C : Ideal R := T.comap (LinearMap.toSpanSingleton R M (a • m))
  have hPC : P ≤ C := fun p hp => by
    change p • a • m ∈ T
    rw [hPN p hp _ hamN]
    exact T.zero_mem
  have hC : ¬ EssMod P C := fun hC => by
    obtain ⟨c, hcC, hc⟩ := hC.exists_isRegMod hprime hgol
    exact ham (hT hamN hc hcC)
  obtain ⟨Y, hYP, hYC⟩ : ∃ Y : Ideal R, ¬ Y ≤ P ∧ Y ⊓ C ≤ P := by
    by_contra! hall
    exact hC ⟨hPC, hall⟩
  -- Adding `m` to the tuple allows `B` to be replaced by `B + Y a`.
  refine hBmax (B ⊔ Submodule.map (LinearMap.toSpanSingleton R R a) Y)
    ⟨k + 1, Fin.cons m f, Fin.cases hmN hfN, fun t ht htf => ?_⟩
    (lt_of_le_of_ne le_sup_left fun heq => hYP fun y hy => hYC ⟨hy, ?_⟩)
  · obtain ⟨b, hb, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.mp ht
    rw [LinearMap.toSpanSingleton_apply, smul_eq_mul] at htf ⊢
    have hbP : b ∈ P := hBf b hb fun i => by
      have h1 : (b + y * a) • f i ∈ T := by simpa using htf i.succ
      rw [add_smul, mul_smul] at h1
      exact (T.add_mem_iff_left (T.smul_mem y (ha i))).mp h1
    refine P.add_mem hbP (P.mul_mem_right a (hYC ⟨hy, ?_⟩))
    have h1 : (b + y * a) • m ∈ T := by simpa using htf 0
    rwa [add_smul, hPN b hbP m hmN, zero_add, mul_smul] at h1
  · have hya : y * a ∈ B := heq ▸ (le_sup_right : _ ≤ B ⊔ _) ⟨y, hy, rfl⟩
    have hyaP : y * a ∈ P := hBf _ hya fun i => by
      rw [mul_smul]; exact T.smul_mem y (ha i)
    change y • a • m ∈ T
    rw [← mul_smul, hPN _ hyaP m hmN]
    exact T.zero_mem

/-- If `P` contains the right annihilator of the nice ideal `F` and `S ⧸ P` is simple, then
`S ⧸ P` acts faithfully on some finite tuple of `F ⧸ F P`. -/
theorem IsNice.exists_tuple (h : Hyp S) (hF : IsNice F) [F.IsTwoSided] (P : Ideal S)
    [P.IsTwoSided] (hP : IsSimpleRing (S ⧸ P)) (hPF : ∀ x ∈ rAnn F, x ∈ P) :
    ∃ (k : ℕ) (f : Fin k → S), (∀ i, f i ∈ F) ∧ ∀ t, (∀ i, f i * t ∈ F * P) → t ∈ P := by
  have hP1 : P ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp (isSimpleRing_iff_isTwoSided_imp.mp hP).1
  obtain ⟨x, hxF, hx⟩ := hF.not_torsion h P hP1 hPF
  have : IsNoetherianRing Sᵐᵒᵖ := h.noeth
  let P' : Ideal Sᵐᵒᵖ := P.toTwoSided.asIdealOpposite
  have hP' : ∀ {y : Sᵐᵒᵖ}, y ∈ P' ↔ unop y ∈ P := fun {y} => by
    rw [TwoSidedIdeal.mem_asIdealOpposite, Ideal.mem_toTwoSided]
  have hP'2 : P'.IsTwoSided := ⟨fun {y} t hy => hP'.mpr (P.mul_mem_left _ (hP'.mp hy))⟩
  -- Two-sided ideals as right submodules.
  let rt : ∀ A : Ideal S, A.IsTwoSided → Submodule Sᵐᵒᵖ S := fun A _ =>
    { carrier := A
      zero_mem' := A.zero_mem
      add_mem' := A.add_mem
      smul_mem' := fun c y hy => A.mul_mem_right (unop c) hy }
  let W := rt (F * P) inferInstance
  have hW : ∀ y : S, W.mkQ y = 0 ↔ y ∈ F * P := fun y => Submodule.Quotient.mk_eq_zero W
  obtain ⟨k, f, hf, hft⟩ := exists_tuple_aux P' (fun G hG2 hPG => by
      let G' : Ideal S :=
        { carrier := {y | op y ∈ G}
          zero_mem' := G.zero_mem
          add_mem' := fun ha hb => G.add_mem ha hb
          smul_mem' := fun c y hy => G.mul_mem_right (op c) hy }
      have hG'2 : G'.IsTwoSided := ⟨fun {y} t hy => G.mul_mem_left (op t) hy⟩
      refine (le_or_eq_top_of_isSimpleRing hP (G := G') fun p hp => hPG (hP'.mpr hp)).imp
        (fun hle y hy => hP'.mpr (hle hy)) fun htop => (Ideal.eq_top_iff_one G).mpr ?_
      exact show (1 : S) ∈ G' from htop ▸ Submodule.mem_top)
    ((rt F inferInstance).map W.mkQ) (by
      rintro p hp _ ⟨y, hy, rfl⟩
      rw [← map_smul]
      exact (hW _).mpr (Ideal.mul_mem_mul hy (hP'.mp hp)))
    (m₀ := W.mkQ x) ⟨x, hxF, rfl⟩ (fun c hc h0 => by
      rw [← map_smul] at h0
      exact hx (unop c) ⟨fun y hy => hP'.mp (hc.2 (op y) (hP'.mpr hy)),
        fun y hy => hP'.mp (hc.1 (op y) (hP'.mpr hy))⟩ ((hW _).mp h0))
  choose f' hf' hff' using hf
  refine ⟨k, f', hf', fun t ht => hP'.mp (hft (op t) fun i => ?_)⟩
  rw [← hff', ← map_smul]
  exact (hW _).mpr (ht i)

/-! ### The right annihilator is maximal -/

/-- An element killed by the left annihilator of a nice ideal inside the prime radical lies in
the prime radical. -/
theorem IsNice.mem_primeRadical (h : Hyp S) (hF : IsNice F) (hFN : ∀ x ∈ F, x ∈ primeRadical S)
    {u : S} (hu : ∀ p ∈ lAnn F, p * u = 0) : u ∈ primeRadical S := by
  classical
  have := hF.two
  obtain ⟨s, hsF, hgen⟩ := h.exists_right_generators F
  have hinf : ∀ t : Finset S, (∀ z ∈ t, z ∈ F) →
      IsEssential (t.inf fun z => leftAnnihilator {z}) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro _; rw [Finset.inf_empty]; exact isEssential_top
    | insert z t _ ih =>
      intro ht
      rw [Finset.inf_insert]
      exact essential_inf (h.mem_primeRadical_iff.mp (hFN z (ht z (Finset.mem_insert_self z t))))
        (ih fun w hw => ht w (Finset.mem_insert_of_mem hw))
  refine h.mem_primeRadical_iff.mpr ((hinf s hsF).mono fun r hr => ?_)
  refine mem_leftAnnihilator_singleton.mpr (hu r fun f hf => ?_)
  have hrs : ∀ z ∈ s, r * z = 0 := fun z hz => mem_leftAnnihilator_singleton.mp
    (Finset.inf_le (f := fun z => leftAnnihilator {z}) hz hr)
  refine hgen (AddMonoidHom.mulLeft r).ker (fun z hz t => ?_) f hf
  change r * (z * t) = 0
  rw [← mul_assoc, hrs z hz, zero_mul]

/-- A nonzero two-sided subideal of a nice ideal `F` is reached from `F` by elements regular
modulo `lAnn F`. -/
theorem IsNice.exists_isRegMod_mul_mem (h : Hyp S) (hF : IsNice F) {K : Ideal S}
    (hK2 : K.IsTwoSided) (hK0 : K ≠ ⊥) (hKF : K ≤ F) {g : S} (hg : g ∈ F) :
    ∃ c, IsRegMod (lAnn F) c ∧ c * g ∈ K := by
  have := hF.two
  have hess : EssMod (lAnn F) (Submodule.comap (LinearMap.toSpanSingleton S S g) K) := by
    refine ⟨fun p hp => ?_, fun Y hY hYE => hY fun y hy => ?_⟩
    · change p * g ∈ K
      rw [show p * g = 0 from hp g hg]
      exact K.zero_mem
    · by_cases hyg : y * g = 0
      · exact hYE ⟨hy, by change y * g ∈ K; rw [hyg]; exact K.zero_mem⟩
      · obtain ⟨z, hz, hz0⟩ := (Submodule.ne_bot_iff _).mp ((hF.ess K hK2 hK0 hKF).2
          (Ideal.span {y * g}) ((Ideal.span_singleton_le_iff_mem _).mpr (F.mul_mem_left y hg))
          (by rwa [Ne, Ideal.span_singleton_eq_bot]))
        obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hz.2
        rw [← mul_assoc] at hz hz0
        exact (hz0 (hYE ⟨Y.mul_mem_left r hy, hz.1⟩ g hg)).elim
  obtain ⟨c, hcK, hc⟩ := hess.exists_isRegMod hF.prime_lAnn (hF.P_86_left_quotient h)
  exact ⟨c, hc, hcK⟩

/-- The right annihilator of a nice ideal inside the prime radical is a maximal two-sided
ideal. -/
theorem IsNice.isCoatom_rAnn (h : Hyp S) (hF : IsNice F) [F.IsTwoSided]
    (hFN : ∀ x ∈ F, x ∈ primeRadical S) : IsCoatom (rAnn F) := by
  have hmem : ∀ {x : S}, x ∈ rAnn F ↔ ∀ f ∈ F, f * x = 0 := TwoSidedIdeal.mem_mk' ..
  have hne : rAnn F ≠ ⊤ := fun htop => hF.ne_bot ((Submodule.eq_bot_iff _).mpr fun f hf => by
    simpa using hmem.mp (htop ▸ TwoSidedIdeal.mem_top S : (1 : S) ∈ rAnn F) f hf)
  obtain ⟨M, hM, hle⟩ := TwoSidedIdeal.exists_le_coatom hne
  rcases hle.eq_or_lt with heq | hlt
  · rwa [heq]
  refine (hM.1 ((TwoSidedIdeal.one_mem_iff M).mp ?_)).elim
  have hsimple := TwoSidedIdeal.isSimpleRing_quotient_of_isCoatom hM
  have hNM : ∀ x ∈ primeRadical S, x ∈ M := primeRadical_le ⟨hM.1, fun a b hab => by
    simpa only [TwoSidedIdeal.mem_asIdeal] using isPrimeTS_of_le_or_eq_top
      (fun _ _ => le_or_eq_top_of_isSimpleRing hsimple) a b
      fun r => TwoSidedIdeal.mem_asIdeal.mpr (hab r)⟩
  obtain ⟨k, f, hfF, hft⟩ := hF.exists_tuple h M.asIdeal hsimple fun x hx =>
    TwoSidedIdeal.mem_asIdeal.mpr (hle hx)
  have hFM0 : F * M.asIdeal ≠ ⊥ := fun h0 => by
    refine hlt.not_ge fun x hx => hmem.mpr fun f hf => ?_
    exact (Submodule.mem_bot S).mp
      (h0 ▸ Ideal.mul_mem_mul hf (TwoSidedIdeal.mem_asIdeal.mpr hx))
  -- The ideal `G` of elements killed by `lAnn F` and torsion modulo `F`.
  let G : Ideal S :=
    { carrier := {u | ∀ p ∈ lAnn F, p * u = 0}
      zero_mem' := fun p _ => mul_zero p
      add_mem' := fun ha hb p hp => by rw [mul_add, ha p hp, hb p hp, add_zero]
      smul_mem' := fun r u hu p hp => by
        rw [smul_eq_mul, ← mul_assoc]; exact hu _ ((lAnn F).mul_mem_right r hp) } ⊓
    torsionMod (lAnn F) F
  have hG2 : G.IsTwoSided := ⟨fun {u} t hu => ⟨fun p hp => by
    rw [← mul_assoc, hu.1 p hp, zero_mul], hu.2.mono fun e he => by
      change e * (u * t) ∈ F
      rw [← mul_assoc]
      exact F.mul_mem_right t he⟩⟩
  have hgol := hF.P_86_left_quotient h
  obtain ⟨c, hc, hcG⟩ := hF.exists_mul_le h (K := F) (G := G) (fun p hp g hg => hg.1 p hp)
    fun g hg => by
      obtain ⟨c, hcF, hc⟩ := EssMod.exists_isRegMod hF.prime_lAnn hgol hg.2
      exact ⟨c, hc, hcF⟩
  obtain ⟨d, hd, hdF⟩ := hF.exists_mul_le h (K := F * M.asIdeal) (G := F)
    (fun p hp g hg => hp g hg)
    fun g hg => hF.exists_isRegMod_mul_mem h inferInstance hFM0 Ideal.mul_le_left hg
  have ha := hd.mul hc
  refine trace_pushout h.fpf (lAnn F) (d * c) ha.2 f (fun p hp i => hp _ (hfF i)) M
    fun t w hw hfw => ⟨?_, fun i => hNM _ (hF.mem_primeRadical h hFN fun p hp => hw p hp i)⟩
  refine TwoSidedIdeal.mem_asIdeal.mp (hft t fun i => ?_)
  have hwG : w i ∈ G := ⟨fun p hp => hw p hp i, essMod_of_isRegMod hgol.1 (fun p hp => by
    change p * w i ∈ F
    rw [hw p hp i]
    exact F.zero_mem) (c := d * c) (by
      change d * c * w i ∈ F
      rw [← hfw i]
      exact F.mul_mem_right t (hfF i)) ha⟩
  rw [hfw i, mul_assoc]
  simpa using hdF _ (by simpa using hcG _ hwG 1) 1

end NiceIdeals

end DartLean.CrossedFPF
