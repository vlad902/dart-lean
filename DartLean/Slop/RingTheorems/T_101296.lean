module

public import DartLean.Slop.FPF.SemiperfectFPFSimpleInjective
public import DartLean.Slop.FPF.FPFN0Helpers
public import DartLean.Slop.RingProperties.P_90.Meta
public import DartLean.Slop.RingProperties.P_79.Meta
public import DartLean.Slop.Distributive.AzumayaExchange
public import DartLean.Slop.Endomorphism.EndModFiniteRankNotSemiArtinian
public import TauCeti.RingTheory.Idempotents.Corner.Jacobson

@[expose] public section

namespace DartLean
namespace SerialFPFSimpleInjective

open MulOpposite

universe u

variable {R : Type u} [Ring R]

/-- A family of right annihilators has a minimal member under right DCC. -/
private theorem exists_minimal_rightAnnihilator (h : P_90.right R)
    {ι : Type*} [Nonempty ι] (X : ι → Set R) :
    ∃ i, ∀ j, {c : R | ∀ x ∈ X j, x * c = 0} ⊆ {c : R | ∀ x ∈ X i, x * c = 0} →
      {c : R | ∀ x ∈ X i, x * c = 0} ⊆ {c : R | ∀ x ∈ X j, x * c = 0} := by
  classical
  let A : ι → Set R := fun i => {c | ∀ x ∈ X i, x * c = 0}
  change ∃ i, ∀ j, A j ⊆ A i → A i ⊆ A j
  by_contra! hnone
  choose next hle hne using hnone
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  let s : ℕ → ι := fun n => next^[n] i₀
  have hs (n : ℕ) : s (n + 1) = next (s n) := Function.iterate_succ_apply' _ _ _
  have hshape (n : ℕ) : ∃ Y : Set Rᵐᵒᵖ,
      unop ⁻¹' A (s n) = {a | ∀ y ∈ Y, a * y = 0} := by
    refine ⟨op '' X (s n), ?_⟩
    ext c
    constructor
    · rintro hc _ ⟨x, hx, rfl⟩
      exact unop_injective (by simpa using hc x hx)
    · intro hc x hx
      have hcx := congrArg unop (hc (op x) ⟨x, hx, rfl⟩)
      simpa using hcx
  have hmono (n : ℕ) : unop ⁻¹' A (s (n + 1)) ⊆ unop ⁻¹' A (s n) := by
    rw [hs n]
    exact Set.preimage_mono (hle (s n))
  obtain ⟨n, hn⟩ := h (fun n => unop ⁻¹' A (s n)) hshape hmono
  apply hne (s n)
  intro c hc
  have hstep := hn (show op c ∈ unop ⁻¹' A (s n) from hc)
  exact hs n ▸ hstep

/-- A finitely solvable system of equations for a right multiplier has a simultaneous
solution under right DCC on annihilators. -/
theorem exists_mul_of_finite (h : P_90.right R) (I : Ideal R) (f : I →ₗ[R] R)
    (hsolve : ∀ t : Finset I, ∃ c : R, ∀ x ∈ t, (x : R) * c = f x) :
    ∃ c : R, ∀ x : I, (x : R) * c = f x := by
  classical
  let X (t : Finset I) : Set R := Subtype.val '' (t : Set I)
  obtain ⟨t, ht⟩ := exists_minimal_rightAnnihilator h X
  obtain ⟨c, hc⟩ := hsolve t
  refine ⟨c, fun x => ?_⟩
  let t' := insert x t
  have hle : X t ⊆ X t' := Set.image_mono (by
    intro y hy
    exact Finset.mem_insert_of_mem hy)
  have hmin := ht t' (fun a ha y hy => ha y (hle hy))
  obtain ⟨d, hd⟩ := hsolve t'
  have hcd : c - d ∈ {a : R | ∀ y ∈ X t, y * a = 0} := by
    rintro _ ⟨y, hy, rfl⟩
    rw [mul_sub, hc y hy, hd y (Finset.mem_insert_of_mem hy), sub_self]
  have h0 := hmin hcd x.val ⟨x, Finset.mem_insert_self x t, rfl⟩
  rw [mul_sub, hd x (Finset.mem_insert_self x t)] at h0
  exact sub_eq_zero.mp h0

/-- A split map between the principal left ideals of local idempotents is an isomorphism. -/
private theorem equiv_of_split {e g a b : R} (he : IsLocalIdempotent e)
    (hg : IsLocalIdempotent g) (hea : e * a = a) (hag : a * g = a)
    (hgb : g * b = b) (hbe : b * e = b) (hab : a * b = e) :
    Nonempty (↥(Ideal.span ({e} : Set R)) ≃ₗ[R] ↥(Ideal.span ({g} : Set R))) := by
  have hba₀ : IsIdempotentElem (b * a) := by
    change b * a * (b * a) = _
    rw [mul_assoc, ← mul_assoc a, hab, ← mul_assoc, hbe]
  have hba : b * a = g := by
    rcases hg.mem_jacobson_or_isUnit (b * a) (by rw [← mul_assoc, hgb])
        (by rw [mul_assoc, hag]) with hJ | ⟨v, -, hv, huv, -⟩
    · have hz := eq_zero_of_isIdempotentElem_of_mem_jacobson hba₀ hJ
      exact (he.ne_zero (calc
        e = a * (b * a) * b := by rw [← mul_assoc a, hab, hea, hab]
        _ = 0 := by rw [hz, mul_zero, zero_mul])).elim
    · calc
        b * a = (b * a) * g := by rw [mul_assoc, hag]
        _ = (b * a) * ((b * a) * v) := by rw [huv]
        _ = g := by rw [← mul_assoc, hba₀.eq, huv]
  let F := FaithPage.mulRightMap (e := e) hag hg.isIdempotentElem
  let G := FaithPage.mulRightMap (e := g) hbe he.isIdempotentElem
  refine ⟨LinearEquiv.ofLinearMap F G ?_ ?_⟩
  · ext x
    change (x : R) * b * a = (x : R)
    rw [mul_assoc, hba]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self hg.isIdempotentElem).mp x.property
  · ext x
    change (x : R) * a * b = (x : R)
    rw [mul_assoc, hab]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self he.isIdempotentElem).mp x.property

/-- Off-diagonal entries between distinct basic columns lie in the Jacobson radical. -/
private theorem cross_mem_jacobson {e g a : R} (he : IsLocalIdempotent e)
    (hg : IsLocalIdempotent g) (hea : e * a = a) (hag : a * g = a)
    (hne : ¬ Nonempty (↥(Ideal.span ({e} : Set R)) ≃ₗ[R] ↥(Ideal.span ({g} : Set R)))) :
    a ∈ Ring.jacobson R := by
  rw [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  intro t
  let d := g * t * a
  have hgd : g * d = d := by simp only [d, ← mul_assoc, hg.isIdempotentElem.eq]
  have hdg : d * g = d := by simp only [d, mul_assoc, hag]
  have hdJ : d ∈ Ring.jacobson R := by
    rcases hg.mem_jacobson_or_isUnit d hgd hdg with hd | ⟨v, hgv, hvg, -, hvd⟩
    · exact hd
    · exact (hne (by
        have h : (v * t * e) * a = g := by
          calc
            (v * t * e) * a = v * t * a := by rw [mul_assoc (v * t), hea]
            _ = (v * g) * t * a := by rw [hvg]
            _ = v * d := by simp only [d, mul_assoc]
            _ = g := hvd
        obtain ⟨f⟩ := equiv_of_split hg he
          (show g * (v * t * e) = _ by simp only [← mul_assoc, hgv])
          (show (v * t * e) * e = _ by simp only [mul_assoc, he.isIdempotentElem.eq])
          hea hag h
        exact ⟨f.symm⟩)).elim
  have hunit := (TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left.mp hdJ) 1
  have hunit' : IsUnit (1 + (t * a) * g) := by
    simpa only [d, one_mul, ← mul_assoc, hag] using
      (TauCeti.isUnit_one_add_mul_comm (a := g) (b := t * a)).mp (by simpa only [one_mul, d, mul_assoc] using hunit)
  simpa only [mul_assoc, hag] using hunit'

section Basic

variable {n : ℕ} {e : Fin n → R} (hc : CompleteOrthogonalIdempotents e)
variable (hloc : ∀ i, IsLocalIdempotent (e i))
variable (hsep : ∀ i j, i ≠ j →
  ¬ Nonempty (↥(Ideal.span ({e i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({e j} : Set R))))

include hc hloc hsep in
/-- A nonzero left ideal in a basic column contains a nonzero right-stable left ideal. -/
private theorem exists_core_element (hfpf : P_79.{u}.left R) (j : Fin n)
    (L : Ideal R) (hL : L ≤ Ideal.span {e j}) (hL₀ : L ≠ ⊥) :
    ∃ x : R, x ≠ 0 ∧ ∀ r : R, x * r ∈ L := by
  classical
  by_contra! hn
  have : FaithfulSMul R (R ⧸ L) := ⟨fun {a b} hab => by
    apply sub_eq_zero.mp
    by_contra hne
    obtain ⟨r, hr⟩ := hn (a - b) hne
    apply hr
    have heq := hab (L.mkQ r)
    rw [← map_smul, ← map_smul, ← sub_eq_zero, ← map_sub] at heq
    exact (Submodule.Quotient.mk_eq_zero L).mp (by simpa [sub_mul, smul_eq_mul] using heq)⟩
  obtain ⟨m, a, z, hz, hsum⟩ := FPFN0.exists_sum_eq_one hfpf L
  obtain ⟨x, hxL, hx₀⟩ := (Submodule.ne_bot_iff _).mp hL₀
  have hxj := (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (hL hxL)
  have hdiag (i : Fin m) : e j * z i * e j ∈ Ring.jacobson R := by
    let d := e j * z i * e j
    rcases (hloc j).mem_jacobson_or_isUnit d
        (by simp only [d, ← mul_assoc, (hc.idem j).eq])
        (by simp only [d, mul_assoc, (hc.idem j).eq]) with hJ | ⟨v, -, -, hdv, -⟩
    · exact hJ
    · exfalso
      apply hx₀
      calc x = x * (d * v) := by rw [hdv, hxj]
        _ = (x * e j * z i) * e j * v := by simp only [d, mul_assoc]
        _ = 0 := by rw [hxj, hz i x hxL, zero_mul, zero_mul]
  have hcol (i : Fin m) : z i * e j ∈ Ring.jacobson R := by
    have hh (k : Fin n) : e k * (z i * e j) ∈ Ring.jacobson R := by
      by_cases h : k = j
      · subst k
        simpa only [mul_assoc] using hdiag i
      exact cross_mem_jacobson (hloc k) (hloc j)
        (by simp only [← mul_assoc, (hc.idem k).eq])
        (by simp only [mul_assoc, (hc.idem j).eq]) (hsep k j h)
    simpa only [← Finset.sum_mul, hc.complete, one_mul] using
      (Ring.jacobson R).sum_mem (fun k (_ : k ∈ Finset.univ) => hh k)
  apply (hloc j).not_mem_jacobson
  have hmem : (∑ i : Fin m, a i * (z i * e j)) ∈ Ring.jacobson R :=
    (Ring.jacobson R).sum_mem (fun i _ => (Ring.jacobson R).mul_mem_left _ (hcol i))
  simpa only [← mul_assoc, ← Finset.sum_mul, hsum, one_mul] using hmem

private abbrev row (e : R) : Ideal Rᵐᵒᵖ := Ideal.span {op e}

private theorem mem_row {e : R} (he : IsIdempotentElem e) {x : Rᵐᵒᵖ} :
    x ∈ row e ↔ e * unop x = unop x := by
  simpa only [← unop_inj, unop_mul, unop_op] using
    (TauCeti.mem_span_singleton_iff_mul_eq_self (show IsIdempotentElem (op e) from
      unop_injective he.eq) (x := x))

/-- The largest two-sided ideal in the left ideal `Re`, viewed on the right. -/
private def columnCore (e : R) : Ideal Rᵐᵒᵖ where
  carrier := {x | ∀ r : R, unop x * r * e = unop x * r}
  zero_mem' := by simp
  add_mem' {x y} hx hy r := by simp only [unop_add, add_mul, hx r, hy r]
  smul_mem' a x hx r := by
    change unop x * unop a * r * e = unop x * unop a * r
    simpa only [mul_assoc] using hx (unop a * r)

private theorem columnCore_mul_left {g : R} {x : Rᵐᵒᵖ} (hx : x ∈ columnCore g) (r : R) :
    op (r * unop x) ∈ columnCore g := by
  intro a
  simpa only [unop_op, mul_assoc] using congrArg (r * ·) (hx a)

private theorem mul_self_of_mem_columnCore {g : R} {x : Rᵐᵒᵖ} (hx : x ∈ columnCore g) :
    unop x * g = unop x := by
  simpa only [mul_one] using hx 1

variable (hchain : ∀ i : Fin n, ∀ I J : Ideal Rᵐᵒᵖ,
  I ≤ Ideal.span {op (e i)} → J ≤ Ideal.span {op (e i)} → I ≤ J ∨ J ≤ I)

include hc hchain in
private theorem eq_row_of_nonzero_cores {i j k : Fin n}
    (hj : row (e i) ⊓ columnCore (e j) ≠ ⊥)
    (hk : row (e i) ⊓ columnCore (e k) ≠ ⊥) : j = k := by
  by_contra hne
  have hex : ∃ x : Rᵐᵒᵖ, x ≠ 0 ∧ x ∈ columnCore (e j) ∧ x ∈ columnCore (e k) := by
    let I : Ideal Rᵐᵒᵖ := row (e i) ⊓ columnCore (e j)
    let J : Ideal Rᵐᵒᵖ := row (e i) ⊓ columnCore (e k)
    have hcmp : I ≤ J ∨ J ≤ I :=
      hchain i I J (show I ≤ row (e i) from inf_le_left) (show J ≤ row (e i) from inf_le_left)
    rcases hcmp with h | h
    · obtain ⟨x, hx, hxne⟩ := (Submodule.ne_bot_iff I).mp hj
      exact ⟨x, hxne, (Submodule.mem_inf.mp hx).2, (Submodule.mem_inf.mp (h hx)).2⟩
    · obtain ⟨x, hx, hxne⟩ := (Submodule.ne_bot_iff J).mp hk
      exact ⟨x, hxne, (Submodule.mem_inf.mp (h hx)).2, (Submodule.mem_inf.mp hx).2⟩
  obtain ⟨x, hx, hj, hk⟩ := hex
  apply hx
  apply unop_injective
  change unop x = 0
  calc
    unop x = (unop x * e j) * e k := by
      rw [mul_self_of_mem_columnCore hj, mul_self_of_mem_columnCore hk]
    _ = 0 := by rw [mul_assoc, hc.ortho hne, mul_zero]

include hc hloc hsep hchain in
/-- In a basic ring the nonzero cores of the columns are supported in distinct rows. -/
private theorem exists_paired_column (hfpf : P_79.{u}.left R) (i : Fin n) :
    ∃ j, row (e i) ⊓ columnCore (e j) ≠ ⊥ ∧ columnCore (e j) ≤ row (e i) := by
  classical
  have hfind (j : Fin n) : ∃ i, row (e i) ⊓ columnCore (e j) ≠ ⊥ := by
    have hspan : Ideal.span ({e j} : Set R) ≠ ⊥ :=
      fun h => (hloc j).ne_zero (Ideal.span_singleton_eq_bot.mp h)
    obtain ⟨y, hy₀, hy⟩ := exists_core_element hc hloc hsep hfpf j _ le_rfl hspan
    have hsum : ∑ k, e k * y = y := by rw [← Finset.sum_mul, hc.complete, one_mul]
    obtain ⟨k, hk⟩ : ∃ k, e k * y ≠ 0 := by
      by_contra! h
      exact hy₀ (hsum ▸ Finset.sum_eq_zero (fun k (_ : k ∈ Finset.univ) => h k))
    refine ⟨k, (Submodule.ne_bot_iff _).mpr ⟨op (e k * y), ⟨?_, ?_⟩, ?_⟩⟩
    · exact (mem_row (hc.idem k)).mpr (by rw [unop_op, ← mul_assoc, (hc.idem k).eq])
    · exact columnCore_mul_left (x := op y) (fun r =>
        (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (hy r)) (e k)
    · exact fun h => hk (congrArg unop h)
  choose μ hμ using hfind
  have hinj : Function.Injective μ := by
    intro j k heq
    exact eq_row_of_nonzero_cores hc hchain (heq ▸ hμ j) (hμ k)
  have hsurj : Function.Surjective μ := Finite.surjective_of_injective hinj
  obtain ⟨j, rfl⟩ := hsurj i
  refine ⟨j, hμ j, fun x hx => ?_⟩
  have hz (k : Fin n) (hkj : k ≠ j) : e (μ k) * unop x = 0 := by
    by_contra hne
    apply hkj
    refine eq_row_of_nonzero_cores hc hchain (hμ k)
      ((Submodule.ne_bot_iff _).mpr ⟨op (e (μ k) * unop x), ⟨?_, ?_⟩, ?_⟩)
    · exact (mem_row (hc.idem (μ k))).mpr (by rw [unop_op, ← mul_assoc, (hc.idem _).eq])
    · exact columnCore_mul_left hx (e (μ k))
    · exact fun h => hne (congrArg unop h)
  refine (mem_row (hc.idem (μ j))).mpr ?_
  calc
    e (μ j) * unop x = ∑ k, e (μ k) * unop x := by
      symm
      exact Finset.sum_eq_single j (fun k _ hkj => hz k hkj) (by simp)
    _ = ∑ k, e k * unop x := Equiv.sum_comp (Equiv.ofBijective μ ⟨hinj, hsurj⟩)
      (fun k => e k * unop x)
    _ = unop x := by rw [← Finset.sum_mul, hc.complete, one_mul]

include hchain in
private theorem atom_le_of_nonzero_le_row {i : Fin n} {S L : Ideal Rᵐᵒᵖ}
    (hS : IsAtom S) (hSi : S ≤ row (e i)) (hL : L ≤ row (e i)) (hL₀ : L ≠ ⊥) :
    S ≤ L := by
  rcases hchain i S L hSi hL with h | h
  · exact h
  · exact (isAtom_iff_le_of_ge.mp hS).2 L hL₀ h

include hc hloc hsep hchain in
/-- A simple right ideal in a basic row is an essential simple left ideal in the paired
column. The left-ideal statement is expressed on the same elements via `op`. -/
private theorem exists_paired_atom (hfpf : P_79.{u}.left R) {i : Fin n}
    {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) (hSi : S ≤ row (e i)) :
    ∃ (j : Fin n) (L : Ideal R), (∀ x : R, x ∈ L ↔ op x ∈ S) ∧ IsAtom L ∧
      L ≤ Ideal.span {e j} ∧
      ∀ K : Ideal R, K ≤ Ideal.span {e j} → K ≠ ⊥ → L ≤ K := by
  obtain ⟨j, hne, hle⟩ := exists_paired_column hc hloc hsep hchain hfpf i
  have hcore : S ≤ columnCore (e j) :=
    atom_le_of_nonzero_le_row hchain hS hSi hle (fun h => hne (by rw [h, inf_bot_eq]))
  let L : Ideal R :=
    { carrier := {x | op x ∈ S}
      zero_mem' := S.zero_mem
      add_mem' := fun hx hy => S.add_mem hx hy
      smul_mem' := fun r x hx => by
        change op (r * x) ∈ S
        let g := LinearMap.mulRight Rᵐᵒᵖ (op r)
        have hval : op (r * x) ∈ Submodule.map g S := ⟨op x, hx, rfl⟩
        by_cases h0 : Submodule.map g S = ⊥
        · rw [h0] at hval
          rw [(Submodule.mem_bot Rᵐᵒᵖ).mp hval]
          exact S.zero_mem
        · have hgi : Submodule.map g S ≤ row (e i) := by
            rintro _ ⟨y, hy, rfl⟩
            exact hle (columnCore_mul_left (hcore hy) r)
          exact atom_le_of_nonzero_le_row hchain (isAtom_map_of_isAtom g hS h0)
            hgi hSi hS.1 hval }
  have hL₀ : L ≠ ⊥ := by
    obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff _).mp hS.1
    exact (Submodule.ne_bot_iff _).mpr ⟨unop x, hx, fun h => hx₀ (unop_injective h)⟩
  have hL : L ≤ Ideal.span {e j} := fun x hx =>
    (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mpr
      (mul_self_of_mem_columnCore (hcore hx))
  have hLK (K : Ideal R) (hK : K ≤ Ideal.span {e j}) (hK₀ : K ≠ ⊥) : L ≤ K := by
    obtain ⟨x, hx₀, hx⟩ := exists_core_element hc hloc hsep hfpf j K hK hK₀
    have hxc : op x ∈ columnCore (e j) := fun r =>
      (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (hK (hx r))
    have hxs : Ideal.span ({op x} : Set Rᵐᵒᵖ) ≤ columnCore (e j) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxc)
    have hxn : Ideal.span ({op x} : Set Rᵐᵒᵖ) ≠ ⊥ :=
      fun h => hx₀ (congrArg unop (Ideal.span_singleton_eq_bot.mp h))
    have hSx := atom_le_of_nonzero_le_row hchain hS hSi (hxs.trans hle) hxn
    intro y hy
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp (hSx hy)
    have h : x * unop r = y := congrArg unop hr
    exact h ▸ hx (unop r)
  exact ⟨j, L, fun _ => Iff.rfl,
    isAtom_iff_le_of_ge.mpr ⟨hL₀, fun K hKn hKl => hLK K (hKl.trans hL) hKn⟩, hL, hLK⟩

include hc hloc in
/-- A uniform column containing a nonzero element annihilated by the radical on the
right is left injective. -/
private theorem column_injective (hfpf : P_79.{u}.left R) (j : Fin n)
    (huni : IsUniformSubmodule (Ideal.span ({e j} : Set R) : Submodule R R))
    {s : R} (hs₀ : s ≠ 0) (hs : s ∈ Ideal.span ({e j} : Set R))
    (hsrad : ∀ a ∈ Ring.jacobson R, s * a = 0) :
    Module.Injective R ↥(Ideal.span ({e j} : Set R)) := by
  let Q := ↥(Ideal.span ({e j} : Set R))
  let q : Q := ⟨e j, Ideal.mem_span_singleton_self _⟩
  have hgen (x : Q) : x = (x : R) • q :=
    Subtype.ext ((TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp x.property).symm
  have hiso (g : Q →ₗ[R] Q) (hg : Function.Injective g) : Function.Surjective g := by
    let a : R := (g q : R)
    have hleft : e j * a = a := by
      change ((e j • g q : Q) : R) = _
      rw [← map_smul, ← hgen q]
    have hright := (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp (g q).property
    have hformula (x : Q) : (g x : R) = (x : R) * a := by
      conv_lhs => rw [hgen x]
      rw [map_smul]
      rfl
    rcases (hloc j).mem_jacobson_or_isUnit a hleft hright with ha | ⟨b, -, hb, -, hba⟩
    · exact (hs₀ (congrArg Subtype.val (hg (by
        apply Subtype.ext
        rw [hformula ⟨s, hs⟩, hsrad _ ha, map_zero]
        rfl : g ⟨s, hs⟩ = g 0)))).elim
    · intro x
      refine ⟨⟨(x : R) * b, (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mpr
        (by rw [mul_assoc, hb])⟩, Subtype.ext ?_⟩
      rw [hformula]
      change (x : R) * b * a = (x : R)
      rw [mul_assoc, hba]
      exact (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem j)).mp x.property
  obtain ⟨E, _, _, ι, hhull⟩ := exists_isInjectiveHull (R := R) Q
  have hι : Function.Surjective ι := by
    intro v
    let U : Submodule R E := ι.range ⊔ Submodule.span R {v}
    have hle : ι.range ≤ U := le_sup_left
    have : Module.Finite R Q := Module.Finite.of_fg (Submodule.fg_span_singleton _)
    have : Module.Finite R U := by
      refine Module.Finite.of_fg (Submodule.FG.sup ?_ (Submodule.fg_span_singleton _))
      rw [← Submodule.map_top]
      exact Module.Finite.fg_top.map ι
    let f₀ : Q →ₗ[R] U := ι.codRestrict U fun x => hle (LinearMap.mem_range_self _ x)
    have hf₀ : Function.Injective f₀ :=
      fun _ _ h => hhull.injective_map (congrArg Subtype.val h)
    obtain ⟨θ, ρ, hsplit⟩ := PageFPF.exists_split_of_injective hfpf hc hloc j f₀ hf₀
    have hρ : Function.Injective ρ := by
      rw [← LinearMap.ker_eq_bot]
      by_contra hker
      have hθ : θ.range ≠ ⊥ := by
        intro h
        have hq : θ q = 0 := by
          have hmem := LinearMap.mem_range_self θ q
          rwa [h, Submodule.mem_bot] at hmem
        have hq₀ : q = 0 := by rw [← hsplit q, hq, map_zero]
        exact (hloc j).ne_zero (congrArg Subtype.val hq₀)
      obtain ⟨y, ⟨hyker, x, rfl⟩, hy₀⟩ := (Submodule.ne_bot_iff _).mp
        (SPFPF.inf_ne_bot_of_hull (PageFPF.isUniformSubmodule_top_span huni) hhull hle hker hθ)
      change ρ (θ x) = 0 at hyker
      rw [hsplit] at hyker
      have hx : x = 0 := hyker
      exact hy₀ (by rw [hx, map_zero])
    obtain ⟨x, hx⟩ := hiso (ρ.comp f₀) (hρ.comp hf₀)
      (ρ ⟨v, Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)⟩)
    exact ⟨x, congrArg Subtype.val (hρ hx)⟩
  exact injective_of_linearEquiv (LinearEquiv.ofBijective ι ⟨hhull.injective_map, hι⟩).symm
    hhull.injective_module

include hc hloc hsep in
/-- An injective paired column separates a nonzero element fixed by the row idempotent. -/
private theorem separates_of_column {M : Type u} [AddCommGroup M] [Module R M]
    {i j : Fin n} (hinj : Module.Injective R ↥(Ideal.span ({e j} : Set R)))
    {q : M} (hq₀ : q ≠ 0) (hq : e i • q = q)
    {s : R} (hs₀ : s ≠ 0) (hs : s ∈ Ideal.span ({e j} : Set R)) (hsi : e i * s = s)
    (hsJ : ∀ a ∈ Ring.jacobson R, a * s = 0) :
    ∃ H : M →ₗ[R] ↥(Ideal.span ({e j} : Set R)), H q ≠ 0 := by
  classical
  let P : Ideal R := Ideal.span {e i}
  let p : P := ⟨e i, Ideal.mem_span_singleton_self _⟩
  let F : P →ₗ[R] M := (LinearMap.toSpanSingleton R M q).domRestrict P
  let G : P →ₗ[R] ↥(Ideal.span ({e j} : Set R)) :=
    ((LinearMap.mulRight R s).domRestrict P).codRestrict _ fun a =>
      (Ideal.span ({e j} : Set R)).mul_mem_left a.val hs
  have hker : F.ker ≤ G.ker := by
    intro a ha
    change (a : R) • q = 0 at ha
    apply Subtype.ext
    change (a : R) * s = 0
    have hae := (TauCeti.mem_span_singleton_iff_mul_eq_self (hc.idem i)).mp a.property
    have hpart (k : Fin n) : e k * (a : R) * s = 0 := by
      by_cases hki : k = i
      · subst k
        let d := e i * (a : R)
        have hdi : d * e i = d := by simp only [d, mul_assoc, hae]
        rcases (hloc i).mem_jacobson_or_isUnit d
          (by simp only [d, ← mul_assoc, (hc.idem i).eq]) hdi with hd | ⟨v, -, -, -, hvd⟩
        · exact hsJ _ hd
        · exfalso
          apply hq₀
          calc q = (v * d) • q := by rw [hvd, hq]
            _ = v • (e i • ((a : R) • q)) := by simp only [d, mul_smul]
            _ = 0 := by rw [ha, smul_zero, smul_zero]
      · exact hsJ _ (cross_mem_jacobson (hloc k) (hloc i)
          (by rw [← mul_assoc, (hc.idem k).eq]) (by rw [mul_assoc, hae]) (hsep k i hki))
    calc
      (a : R) * s = ∑ k, e k * (a : R) * s := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hc.complete, one_mul]
      _ = 0 := Finset.sum_eq_zero fun k _ => hpart k
  let H₀ : F.range →ₗ[R] ↥(Ideal.span ({e j} : Set R)) :=
    (F.ker.liftQ G hker).comp F.quotKerEquivRange.symm.toLinearMap
  have hqp : F p = q := hq
  have hgq : (G p : R) = s := hsi
  let := hinj
  obtain ⟨H, hH⟩ := Module.Injective.extension_property R _ _ _ F.range.subtype
    (Submodule.injective_subtype _) H₀
  refine ⟨H, fun h => hs₀ ?_⟩
  have hh := DFunLike.congr_fun hH (F.rangeRestrict p)
  have hcalc : H (F p) = G p := by
    change H (F p) = H₀ (F.rangeRestrict p) at hh
    rw [hh]
    change (F.ker.liftQ G hker) (F.quotKerEquivRange.symm (F.rangeRestrict p)) = G p
    change (F.ker.liftQ G hker) (F.quotKerEquivRange.symm
      ⟨F p, LinearMap.mem_range_self F p⟩) = G p
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  rw [hqp, h] at hcalc
  rw [← hgq, ← hcalc]
  rfl

include hc hloc hsep in
/-- Every finite right-ideal system with output in a row paired to an injective column
can be solved by one left multiplier. -/
private theorem solve_finite_of_column {i j : Fin n}
    (hinj : Module.Injective R ↥(Ideal.span ({e j} : Set R)))
    {s : R} (hs₀ : s ≠ 0) (hs : s ∈ Ideal.span ({e j} : Set R)) (hsi : e i * s = s)
    (hsJ : ∀ a ∈ Ring.jacobson R, a * s = 0)
    (I : Ideal Rᵐᵒᵖ) (f : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ) (hf : f.range ≤ row (e i))
    {ι : Type u} [Finite ι] (x : ι → I) :
    ∃ c : Rᵐᵒᵖ, ∀ k, (x k : Rᵐᵒᵖ) * c = f (x k) := by
  classical
  let := Fintype.ofFinite ι
  let X : ι → R := fun k => unop (x k : Rᵐᵒᵖ)
  let Y : ι → R := fun k => unop (f (x k))
  let L := Submodule.span R ({X} : Set (ι → R))
  have hYi : e i • Y = Y := funext fun k =>
    (mem_row (hc.idem i)).mp (hf (LinearMap.mem_range_self f (x k)))
  have hYL : Y ∈ L := by
    by_contra hY
    let q := L.mkQ Y
    have hq₀ : q ≠ 0 := fun h => hY ((Submodule.Quotient.mk_eq_zero L).mp h)
    have hq : e i • q = q := by rw [show q = L.mkQ Y from rfl, ← map_smul, hYi]
    obtain ⟨H, hH⟩ := separates_of_column hc hloc hsep hinj hq₀ hq hs₀ hs hsi hsJ
    let g : (ι → R) →ₗ[R] R := (Ideal.span ({e j} : Set R)).subtype ∘ₗ H ∘ₗ L.mkQ
    have hgX : g X = 0 := by
      have hX : L.mkQ X = 0 := (Submodule.Quotient.mk_eq_zero L).mpr
        (Submodule.subset_span (Set.mem_singleton X))
      simp only [g, LinearMap.comp_apply, hX, map_zero]
    let z (k : ι) : R := g (Pi.single k 1)
    have hg (w : ι → R) : g w = ∑ k, w k * z k := by
      calc g w = ∑ k, g (Pi.single k (w k)) := by rw [← map_sum, Finset.univ_sum_single]
        _ = _ := Finset.sum_congr rfl fun k _ => by
          have h : Pi.single k (w k) = w k • (Pi.single k (1 : R)) := by rw [← Pi.single_smul, smul_eq_mul, mul_one]
          rw [h, map_smul]; rfl
    let v : I := ∑ k, (op (z k)) • x k
    have hv : v = 0 := by
      apply Subtype.ext
      apply unop_injective
      change unop (v : Rᵐᵒᵖ) = 0
      simp only [v, Submodule.coe_sum, Submodule.coe_smul, smul_eq_mul, unop_mul, unop_op,
        Finset.unop_sum]
      exact (hg X).symm.trans hgX
    have hgY : g Y = 0 := by
      rw [hg]
      have h := congrArg unop (show f v = 0 by rw [hv, map_zero])
      simpa only [v, map_sum, map_smul, smul_eq_mul, Finset.unop_sum, unop_mul, unop_op, unop_zero, Y]
        using h
    exact hH (Subtype.ext hgY)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hYL
  exact ⟨op c, fun k => unop_injective (congrFun hc k)⟩

include hc hloc hsep hchain in
/-- A right row with nonzero socle is injective in the basic case. -/
private theorem injective_row_basic (hfpf : P_79.{u}.left R) (hdcc : P_90.left R)
    {i : Fin n} {S : Ideal Rᵐᵒᵖ} (hS : IsAtom S) (hSi : S ≤ row (e i)) :
    Module.Injective Rᵐᵒᵖ ↥(row (e i)) := by
  obtain ⟨j, L, hL, hLa, hLj, hLmin⟩ := exists_paired_atom hc hloc hsep hchain hfpf hS hSi
  obtain ⟨s, hs, hs₀⟩ := (Submodule.ne_bot_iff L).mp hLa.1
  have hsS := (hL s).mp hs
  have hsL (a : R) (ha : a ∈ Ring.jacobson R) : a * s = 0 := by
    have : IsSimpleModule R ↥L := isSimpleModule_iff_isAtom.mpr hLa
    exact congrArg Subtype.val (Module.mem_annihilator.mp
      (IsSemisimpleModule.jacobson_le_annihilator R ↥L ha) ⟨s, hs⟩)
  have hsR (a : R) (ha : a ∈ Ring.jacobson R) : s * a = 0 := by
    have : IsSimpleModule Rᵐᵒᵖ ↥S := isSimpleModule_iff_isAtom.mpr hS
    have hz : op a • (⟨op s, hsS⟩ : S) = 0 :=
      Module.mem_annihilator.mp (IsSemisimpleModule.jacobson_le_annihilator Rᵐᵒᵖ ↥S
        (TauCeti.Ring.op_mem_jacobson_mulOpposite_iff.mpr ha)) _
    exact congrArg (fun x : S => unop x.val) hz
  have huni : IsUniformSubmodule (Ideal.span ({e j} : Set R) : Submodule R R) := by
    refine ⟨fun h => hs₀ ((Submodule.mem_bot R).mp (h ▸ hLj hs)), ?_⟩
    intro A B hA hB hA₀ hB₀ hbot
    have hab : s ∈ A ⊓ B := ⟨hLmin A hA hA₀ hs, hLmin B hB hB₀ hs⟩
    exact hs₀ ((Submodule.mem_bot R).mp (hbot ▸ hab))
  have hinj := column_injective hc hloc hfpf j huni hs₀ (hLj hs) hsR
  refine Module.Baer.injective (fun I f => ?_)
  let g : I →ₗ[Rᵐᵒᵖ] Rᵐᵒᵖ := (row (e i)).subtype.comp f
  have hg : g.range ≤ row (e i) := by
    rintro _ ⟨x, rfl⟩
    exact (f x).property
  obtain ⟨c, hc'⟩ := exists_mul_of_finite (RingProperty.right_op_of_left R hdcc) I g
    (fun t => by
      obtain ⟨c, h⟩ := solve_finite_of_column hc hloc hsep hinj hs₀ (hLj hs)
        ((mem_row (hc.idem i)).mp (hSi hsS)) hsL I g hg (fun x : t => x.val)
      exact ⟨c, fun x hx => h ⟨x, hx⟩⟩)
  let F : Rᵐᵒᵖ →ₗ[Rᵐᵒᵖ] ↥(row (e i)) :=
    (LinearMap.mulRight Rᵐᵒᵖ (c * op (e i))).codRestrict _ (fun x =>
      Ideal.mem_span_singleton'.mpr ⟨x * c, mul_assoc _ _ _⟩)
  refine ⟨F, fun x hx => Subtype.ext ?_⟩
  change x * (c * op (e i)) = (f ⟨x, hx⟩ : Rᵐᵒᵖ)
  rw [← mul_assoc, hc' ⟨x, hx⟩]
  exact (TauCeti.mem_span_singleton_iff_mul_eq_self
    (show IsIdempotentElem (op (e i)) from unop_injective (hc.idem i).eq)).mp
      (f ⟨x, hx⟩).property

end Basic

/-- Extension into each socle-bearing summand gives extension of every simple-image map. -/
private theorem simple_injective_of_rows {m : ℕ} {a : Fin m → R}
    (ha : CompleteOrthogonalIdempotents a)
    (hinj : ∀ i, (∃ S : Ideal R, IsAtom S ∧ S ≤ Ideal.span {a i}) →
      Module.Injective R ↥(Ideal.span ({a i} : Set R))) : P_107.left R := by
  classical
  intro I f hsimple
  have hS : IsAtom f.range := isSimpleModule_iff_isAtom.mp hsimple
  have hext (i : Fin m) : ∃ g : R →ₗ[R] R, ∀ x : I, g x.val = f x * a i := by
    let ρ := LinearMap.mulRight R (a i)
    let p := ρ.comp f
    by_cases h0 : p.range = ⊥
    · refine ⟨0, fun x => ?_⟩
      have hpx := LinearMap.mem_range_self p x
      rw [h0, Submodule.mem_bot] at hpx
      exact hpx.symm
    · let J : Ideal R := Ideal.span {a i}
      have hJi : p.range ≤ J := by
        rintro _ ⟨x, rfl⟩
        exact Ideal.mem_span_singleton'.mpr ⟨f x, rfl⟩
      have hp : p.range = Submodule.map ρ f.range := LinearMap.range_comp _ _
      have hA : IsAtom p.range :=
        hp ▸ isAtom_map_of_isAtom ρ hS (hp ▸ h0)
      obtain ⟨g, hg⟩ := Module.Baer.of_injective (hinj i ⟨p.range, hA, hJi⟩) I
        (p.codRestrict J fun x => hJi (LinearMap.mem_range_self p x))
      exact ⟨J.subtype.comp g, fun x => congrArg Subtype.val (hg x.val x.property)⟩
  choose g hg using hext
  refine ⟨∑ i, g i, fun x hx => ?_⟩
  calc
    (∑ i, g i) x = ∑ i, f ⟨x, hx⟩ * a i := by
      rw [LinearMap.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hg i ⟨x, hx⟩
    _ = f ⟨x, hx⟩ := by rw [← Finset.mul_sum, ha.complete, mul_one]

/-- A serial decomposition can be indexed by a finite family of nonzero local idempotents. -/
private theorem exists_serial_family (h : P_77.left R) :
    ∃ (m : ℕ) (a : Fin m → R), CompleteOrthogonalIdempotents a ∧
      (∀ i, IsLocalIdempotent (a i)) ∧
      ∀ (i : Fin m) (I J : Ideal R), I ≤ Ideal.span {a i} → J ≤ Ideal.span {a i} → I ≤ J ∨ J ≤ I := by
  classical
  obtain ⟨ι, f, hi, hsup, hchain⟩ := h
  obtain ⟨s, c, hcmem, hsum, hidem, horth⟩ :=
    AzumayaExchange.exists_finset_orthogonal_idempotents f hi hsup
  let t := s.filter (fun i => c i ≠ 0)
  let idx := t.equivFin.symm
  let a : Fin t.card → R := fun i => c (idx i)
  have ht (i : Fin t.card) := Finset.mem_filter.mp (idx i).property
  have hsubset : t ⊆ s := Finset.filter_subset _ _
  have hsum' : ∑ l ∈ t, c l = 1 := by
    rw [← hsum]
    refine Finset.sum_subset hsubset fun i his hit => ?_
    by_contra hc
    exact hit (Finset.mem_filter.mpr ⟨his, hc⟩)
  have ha : CompleteOrthogonalIdempotents a := by
    refine ⟨⟨fun i => hidem _ (ht i).1, fun i j hij => ?_⟩, ?_⟩
    · exact horth _ (ht i).1 _ fun h => hij (idx.injective (Subtype.ext h.symm))
    · rw [← hsum', ← Finset.sum_coe_sort t c]
      exact Equiv.sum_comp idx (fun x : t => c x)
  have hch (i : Fin t.card) (I J : Ideal R)
      (hI : I ≤ Ideal.span {a i}) (hJ : J ≤ Ideal.span {a i}) : I ≤ J ∨ J ≤ I := by
    have hle : Ideal.span {a i} ≤ f (idx i) :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (hcmem _ (ht i).1))
    exact hchain _ I J (hI.trans hle) (hJ.trans hle)
  exact ⟨_, a, ha, fun i => isLocalIdempotent_of_chain (ha.idem i) (ht i).2 (hch i), hch⟩

private theorem local_op {a : R} (ha : IsLocalIdempotent a) : IsLocalIdempotent (op a) := by
  refine ⟨unop_injective ha.isIdempotentElem.eq, fun h => ha.ne_zero (congrArg unop h), ?_⟩
  intro x hax hxa
  rcases ha.mem_jacobson_or_isUnit (unop x) (congrArg unop hxa) (congrArg unop hax)
    with h | ⟨b, hab, hba, hxb, hbx⟩
  · exact Or.inl (TauCeti.Ring.mem_jacobson_mulOpposite_iff.mpr h)
  · exact Or.inr ⟨op b, unop_injective hba, unop_injective hab,
      unop_injective hbx, unop_injective hxb⟩

/-- Isomorphic principal ideals for idempotents give mutually inverse corner multipliers. -/
private theorem multipliers_of_equiv {a b : R} (ha : IsLocalIdempotent a)
    (hb : IsLocalIdempotent b)
    (h : Nonempty (↥(Ideal.span ({a} : Set R)) ≃ₗ[R] ↥(Ideal.span ({b} : Set R)))) :
    ∃ p q : R, a * p = p ∧ p * b = p ∧ b * q = q ∧ q * a = q ∧ p * q = a := by
  obtain ⟨f⟩ := h
  obtain ⟨p, q, hp, hq, hcomp⟩ :=
    SPFPF.exists_mul_of_linearEquiv ha.isIdempotentElem hb.isIdempotentElem f
  refine ⟨a * p, b * q, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, ha.isIdempotentElem.eq]
  · rw [mul_assoc, hp]
  · rw [← mul_assoc, hb.isIdempotentElem.eq]
  · rw [mul_assoc, hq]
  · calc (a * p) * (b * q) = (a * (p * b)) * q := by simp only [mul_assoc]
      _ = a := by rw [hp, hcomp a ha.isIdempotentElem.eq]

/-- The sum of representatives of the principal ideal types is full. -/
private theorem reps_full {m : ℕ} {a : Fin m → R} (ha : CompleteOrthogonalIdempotents a)
    (hloc : ∀ i, IsLocalIdempotent (a i)) (T : Finset (Fin m))
    (hrep : ∀ i, ∃ j ∈ T, Nonempty (↥(Ideal.span ({a i} : Set R)) ≃ₗ[R] ↥(Ideal.span ({a j} : Set R)))) :
    TwoSidedIdeal.span ({∑ j ∈ T, a j} : Set R) = ⊤ := by
  let d := ∑ j ∈ T, a j
  let A := TwoSidedIdeal.span ({d} : Set R)
  have hd : d ∈ A := TwoSidedIdeal.subset_span rfl
  have hA (i : Fin m) : a i ∈ A := by
    obtain ⟨j, hj, h⟩ := hrep i
    obtain ⟨p, q, -, hp, -, -, hpq⟩ := multipliers_of_equiv (hloc i) (hloc j) h
    have hjd := (PageFPF.sum_subset_props ha T).1 j hj
    have hpd : p * d = p := by rw [← hp, mul_assoc, show a j * d = a j from hjd]
    rw [← hpq, ← hpd]
    exact A.mul_mem_right _ _ (A.mul_mem_left _ _ hd)
  apply TwoSidedIdeal.eq_top
  rw [← ha.complete]
  exact A.asIdeal.sum_mem (fun i _ => hA i)

private theorem full_op {d : R} (hfull : TwoSidedIdeal.span ({d} : Set R) = ⊤) :
    TwoSidedIdeal.span ({op d} : Set Rᵐᵒᵖ) = ⊤ := by
  obtain ⟨n, a, b, hsum⟩ := Corner.exists_sum_mul_mul_eq_one hfull
  let A := TwoSidedIdeal.span ({op d} : Set Rᵐᵒᵖ)
  have hd : op d ∈ A := TwoSidedIdeal.subset_span rfl
  have hmem : ∑ i, op (a i * d * b i) ∈ A := A.asIdeal.sum_mem fun i _ => by
    rw [op_mul, op_mul]
    exact A.mul_mem_left _ _ (A.mul_mem_right _ _ hd)
  apply TwoSidedIdeal.eq_top
  rw [← op_one, ← hsum, Finset.op_sum]
  exact hmem

private theorem local_in_corner {d : R} (hd : IsIdempotentElem d) {q : hd.Corner}
    (h : IsLocalIdempotent q.val) : IsLocalIdempotent q := by
  refine ⟨Subtype.ext h.isIdempotentElem.eq, fun hq => h.ne_zero (congrArg Subtype.val hq), ?_⟩
  intro x hqx hxq
  rcases h.mem_jacobson_or_isUnit x.val (congrArg Subtype.val hqx) (congrArg Subtype.val hxq)
    with hJ | ⟨y, hqy, hyq, hxy, hyx⟩
  · exact Or.inl (hd.mem_jacobson_corner_iff.mpr hJ)
  · have hy : y ∈ Subsemigroup.corner d := by
      refine (Subsemigroup.mem_corner_iff hd).mpr ⟨?_, ?_⟩
      · rw [← hqy, ← mul_assoc, Corner.mul_val hd q]
      · rw [← hyq, mul_assoc, Corner.val_mul hd q]
    exact Or.inr ⟨⟨y, hy⟩, Subtype.ext hqy, Subtype.ext hyq,
      Subtype.ext hxy, Subtype.ext hyx⟩

private theorem comap_span_singleton_equiv {B : Type u} [Ring B] (φ : R ≃+* B) (e : R) :
    φ.idealComapOrderIso (Ideal.span ({φ e} : Set B)) = Ideal.span ({e} : Set R) := by
  ext x
  change φ x ∈ Ideal.span ({φ e} : Set B) ↔ x ∈ Ideal.span ({e} : Set R)
  simp only [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨φ.symm b, φ.injective (by rw [map_mul, φ.apply_symm_apply, hb])⟩
  · rintro ⟨r, rfl⟩
    exact ⟨φ r, (map_mul φ r e).symm⟩

attribute [local instance] RingHomInvPair.of_ringEquiv in
private theorem injective_span_equiv {B : Type u} [Ring B] (φ : R ≃+* B) (e : R)
    (h : Module.Injective R ↥(Ideal.span ({e} : Set R))) :
    Module.Injective B ↥(Ideal.span ({φ e} : Set B)) := by
  let F : ↥(Ideal.span ({e} : Set R)) ≃ₛₗ[(φ : R →+* B)] ↥(Ideal.span ({φ e} : Set B)) :=
    { toFun := fun x => ⟨φ x.val, by
        obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp x.property
        exact Ideal.mem_span_singleton'.mpr ⟨φ r, by rw [← map_mul, hr]⟩⟩
      invFun := fun y => ⟨φ.symm y.val, by
        obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp y.property
        exact Ideal.mem_span_singleton'.mpr ⟨φ.symm b, by
          simpa only [map_mul, φ.symm_apply_apply] using congrArg φ.symm hb⟩⟩
      left_inv := fun _ => Subtype.ext (φ.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (φ.apply_symm_apply _)
      map_add' := fun _ _ => Subtype.ext (map_add φ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_mul φ _ _) }
  exact Module.Injective.of_ringEquiv φ F (inj := h)

/-- In the serial decomposition, any summand with nonzero socle is injective. -/
theorem exists_injective_socle_rows (hserial : P_77.left R)
    (hfpf : P_79.{u}.right R) (hdcc : P_90.right R) :
    ∃ (m : ℕ) (a : Fin m → R), CompleteOrthogonalIdempotents a ∧
      ∀ i, (∃ S : Ideal R, IsAtom S ∧ S ≤ Ideal.span {a i}) →
        Module.Injective R ↥(Ideal.span ({a i} : Set R)) := by
  classical
  obtain ⟨m, a, ha, hloc, hchain⟩ := exists_serial_family hserial
  refine ⟨m, a, ha, ?_⟩
  obtain ⟨T, hT, hsep⟩ := SPFPF.exists_reps a
  let d := ∑ j ∈ T, a j
  obtain ⟨hdR, hdL, hd⟩ := PageFPF.sum_subset_props ha T
  have hfull : TwoSidedIdeal.span ({d} : Set R) = ⊤ := reps_full ha hloc T hT
  let hdop : IsIdempotentElem (op d) := unop_injective hd.eq
  let B := hd.Corner
  let E := T.equivFin.symm
  let q : Fin T.card → B := fun i =>
    ⟨a (E i), (Subsemigroup.mem_corner_iff hd).mpr ⟨hdL _ (E i).property, hdR _ (E i).property⟩⟩
  have hq (i : Fin T.card) : IsLocalIdempotent (q i) := local_in_corner hd (hloc (E i))
  have hqC : CompleteOrthogonalIdempotents q := by
    refine ⟨⟨fun i => (hq i).isIdempotentElem, fun i j hij => ?_⟩, ?_⟩
    · exact Subtype.ext (ha.ortho (fun h => hij (E.injective (Subtype.ext h))))
    · apply Subtype.ext
      change Corner.valAddHom hd (∑ i, q i) = d
      rw [map_sum]
      change (∑ i, a (E i)) = d
      rw [show d = ∑ j ∈ T, a j from rfl, ← Finset.sum_coe_sort T a]
      exact Equiv.sum_comp E (fun j : T => a j)
  have hqop : CompleteOrthogonalIdempotents (fun i => op (q i)) := by
    refine ⟨⟨fun i => (local_op (hq i)).isIdempotentElem, fun i j hij => ?_⟩, ?_⟩
    · exact unop_injective (hqC.ortho hij.symm)
    · rw [← Finset.op_sum, hqC.complete, op_one]
  have hsepB (i j : Fin T.card) (hij : i ≠ j) :
      ¬ Nonempty (↥(Ideal.span ({op (q i)} : Set Bᵐᵒᵖ)) ≃ₗ[Bᵐᵒᵖ]
        ↥(Ideal.span ({op (q j)} : Set Bᵐᵒᵖ))) := by
    intro h
    obtain ⟨p, r, hp₁, hp₂, hr₁, hr₂, hpr⟩ :=
      multipliers_of_equiv (local_op (hq i)) (local_op (hq j)) h
    exact hsep (E i) (E i).property (E j) (E j).property
      (fun h => hij (E.injective (Subtype.ext h)))
      (equiv_of_split (hloc (E i)) (hloc (E j))
        (congrArg (fun x : Bᵐᵒᵖ => (unop x).val) hr₂)
        (congrArg (fun x : Bᵐᵒᵖ => (unop x).val) hr₁)
        (congrArg (fun x : Bᵐᵒᵖ => (unop x).val) hp₂)
        (congrArg (fun x : Bᵐᵒᵖ => (unop x).val) hp₁)
        (congrArg (fun x : Bᵐᵒᵖ => (unop x).val) hpr))
  have hchainB (i : Fin T.card) (I J : Ideal B)
      (hI : I ≤ Ideal.span {q i}) (hJ : J ≤ Ideal.span {q i}) : I ≤ J ∨ J ≤ I := by
    have hI' := Corner.spanIdeal_mono hd hI
    have hJ' := Corner.spanIdeal_mono hd hJ
    rw [Corner.spanIdeal_span_singleton] at hI' hJ'
    have hh := hchain (E i) _ _ hI' hJ'
    exact hh.imp (fun h => by simpa only [Corner.cornerIdeal_spanIdeal] using Corner.cornerIdeal_mono hd h)
      (fun h => by simpa only [Corner.cornerIdeal_spanIdeal] using Corner.cornerIdeal_mono hd h)
  let φ : B ≃+* (Bᵐᵒᵖ)ᵐᵒᵖ := RingEquiv.opOp B
  let τ := φ.idealComapOrderIso
  have hτ (i : Fin T.card) : τ (row (op (q i))) = Ideal.span {q i} :=
    comap_span_singleton_equiv φ (q i)
  have hchainBop (i : Fin T.card) (I J : Ideal (Bᵐᵒᵖ)ᵐᵒᵖ)
      (hI : I ≤ row (op (q i))) (hJ : J ≤ row (op (q i))) : I ≤ J ∨ J ≤ I := by
    have hh := hchainB i (τ I) (τ J) (hτ i ▸ τ.monotone hI) (hτ i ▸ τ.monotone hJ)
    exact hh.imp (fun h => τ.le_iff_le.mp h) (fun h => τ.le_iff_le.mp h)
  let φc := opCornerEquivSA hd hdop
  have hfpfB : P_79.{u}.left Bᵐᵒᵖ :=
    P_79.well_defined φc.symm (MP_8_P_79 hdop (full_op hfull) hfpf)
  have hdccB : P_90.left Bᵐᵒᵖ :=
    P_90.well_defined φc.symm (MP_7_P_90 hdop hdcc)
  have hinjB (i : Fin T.card) (S : Ideal B) (hS : IsAtom S) (hSi : S ≤ Ideal.span {q i}) :
      Module.Injective B ↥(Ideal.span ({q i} : Set B)) := by
    have hS' := (τ.symm.isAtom_iff S).mpr hS
    have hSi' : τ.symm S ≤ row (op (q i)) := τ.le_iff_le.mp (by rw [τ.apply_symm_apply, hτ]; exact hSi)
    have hI := injective_row_basic hqop (fun i => local_op (hq i)) hsepB hchainBop hfpfB hdccB hS' hSi'
    have h' := injective_span_equiv φ.symm (φ (q i)) hI
    rwa [φ.symm_apply_apply] at h'
  intro i
  rintro ⟨S, hS, hSi⟩
  obtain ⟨j, hj, hequiv⟩ := hT i
  obtain ⟨p, r, -, hp, -, -, hpr⟩ := multipliers_of_equiv (hloc i) (hloc j) hequiv
  let g := LinearMap.mulRight R p
  have hg (x : R) (hx : x ∈ Ideal.span ({a i} : Set R)) : g x * r = x := by
    change x * p * r = x
    rw [mul_assoc, hpr]
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (ha.idem i)).mp hx
  let S' := Submodule.map g S
  have hS'j : S' ≤ Ideal.span {a j} := by
    rintro _ ⟨x, _, rfl⟩
    exact (TauCeti.mem_span_singleton_iff_mul_eq_self (ha.idem j)).mpr
      (show (x * p) * a j = x * p by rw [mul_assoc, hp])
  have hS' : IsAtom S' := isAtom_map_of_isAtom g hS (by
    obtain ⟨x, hx, hx₀⟩ := (Submodule.ne_bot_iff S).mp hS.1
    refine (Submodule.ne_bot_iff S').mpr ⟨g x, Submodule.mem_map_of_mem hx, fun h => hx₀ ?_⟩
    rw [← hg x (hSi hx), h, zero_mul])
  have hjd : Ideal.span ({a j} : Set R) ≤ Ideal.span {d} := Ideal.span_le.mpr
    (Set.singleton_subset_iff.mpr ((TauCeti.mem_span_singleton_iff_mul_eq_self hd).mpr (hdR j hj)))
  let k := E.symm ⟨j, hj⟩
  have hk : (q k).val = a j := congrArg (fun l : T => a l.val) (E.apply_symm_apply ⟨j, hj⟩)
  have hK : Corner.spanIdeal hd (Ideal.span ({q k} : Set B)) = Ideal.span ({a j} : Set R) := by
    rw [Corner.spanIdeal_span_singleton, hk]
  have hSc := Corner.isAtom_cornerIdeal hd hfull (hS'j.trans hjd) hS'
  have hScle : Corner.cornerIdeal hd S' ≤ Ideal.span ({q k} : Set B) := by
    rw [← Corner.cornerIdeal_spanIdeal hd (Ideal.span ({q k} : Set B)), hK]
    exact Corner.cornerIdeal_mono hd hS'j
  have hJ := Corner.injective_spanIdeal_of_injective hd hfull _ (hinjB k _ hSc hScle)
  rw [hK] at hJ
  obtain ⟨ψ⟩ := hequiv
  exact injective_of_linearEquiv ψ.symm hJ

end SerialFPFSimpleInjective
/-- A right serial left FPF ring with DCC on left annihilators is right simple-injective.

In a full basic corner, the largest two-sided ideals in the columns pair with the uniserial
rows. Each row with nonzero socle pairs with an injective left column, using the splitting
argument of Camillo, *How injective is a semiperfect F.P.F. ring?*, pp. 1952–1953.
The column separates any finite obstruction to extending a Baer map into the row. DCC on
annihilators then gives a single extension on the entire right ideal. Full-corner transfer
gives injectivity of the original socle-bearing rows. No published source is known for the
full implication. -/
@[dart_ring_theorem]
theorem T_101296 {R : Type u} [Ring R] :
    P_77.right R ∧ P_79.{u}.left R ∧ P_90.left R → P_107.right R := by
  rintro ⟨hserial, hfpf, hdcc⟩
  obtain ⟨_, _, ha, hinj⟩ := SerialFPFSimpleInjective.exists_injective_socle_rows hserial
    (RingProperty.right_op_of_left R hfpf) (RingProperty.right_op_of_left R hdcc)
  exact SerialFPFSimpleInjective.simple_injective_of_rows ha hinj

/-- The opposite-handed form of `T_101296`. -/
theorem T_101296_mirror {R : Type u} [Ring R] :
    P_77.left R ∧ P_79.{u}.right R ∧ P_90.right R → P_107.left R := by
  rintro ⟨hserial, hfpf, hdcc⟩
  obtain ⟨_, _, ha, hinj⟩ := SerialFPFSimpleInjective.exists_injective_socle_rows hserial hfpf hdcc
  exact SerialFPFSimpleInjective.simple_injective_of_rows ha hinj

end DartLean
