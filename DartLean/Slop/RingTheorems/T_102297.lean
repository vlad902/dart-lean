module

public import DartLean.Slop.ChainConditions.LocalIdempotents
public import DartLean.Slop.Injectivity.QuotientInjective
public import DartLean.Slop.QuasiFrobenius.QuasiFrobeniusSymmetry
public import DartLean.Slop.RingTheorems.T_101139
public import DartLean.Slop.Socle.MarkovMaxPI

@[expose] public section

/-! # Dual semipotent rings with T-nilpotent radical are max

A radical-annihilated point selects a primitive column. Duality extends maps from the
complementary column by separating the graph. The selected column's left radical
annihilator is then injective over the Jacobson quotient, and these modules detect
simple quotients. The final reduction is Markov, Theorem 1.4. The maximal-avoidance
argument is related to Hajarnavis–Norton, *On dual rings and their modules*, Lemma 3.3.
No published source is known for the exact implication.
-/

namespace DartLean

open DualHeart

namespace DualSemipotentMax

universe u

variable {R : Type u} [Ring R]

local notation "J" => Ring.jacobson R
local notation "A" => R ⧸ Ring.jacobson R

private theorem selector (hd : P_91.left R) (h48 : P_48 R)
    {x : R} (hx : x ≠ 0) (hxJ : ∀ j ∈ J, x * j = 0) :
    ∃ q : R, TauCeti.IsPrimitiveIdempotent q ∧ x * q ≠ 0 ∧
      ∀ y : R, y * q = y → y ≠ 0 → ∃ r : R, x * q = r * y := by
  obtain ⟨N, -, hxN, hN⟩ :=
    P19.exists_le_maximal_notMem (show x ∉ (⊥ : Ideal R) from hx)
  obtain ⟨c, hcN, hxc⟩ := exists_mul_ne_zero hd hxN
  obtain ⟨q, hq, hq0, b, hb⟩ := ZornDual.exists_idempotent_mul h48
    (fun hc => hxc (hxJ c hc))
  have detect (a : R) (ha : a * c ≠ 0) : ∃ r : R, x * c = r * (a * c) := by
    have haN : a ∉ N := fun h => ha (hcN a h)
    have hlt : N < N ⊔ Ideal.span {a} := lt_of_le_of_ne le_sup_left
      (fun he => haN (he ▸ Submodule.mem_sup_right (Ideal.mem_span_singleton_self a)))
    have hxmem : x ∈ N ⊔ Ideal.span {a} := by
      by_contra hn
      exact hN _ bot_le hn hlt
    obtain ⟨n, hn, z, hz, hnx⟩ := Submodule.mem_sup.mp hxmem
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨r, ?_⟩
    rw [← hnx, add_mul, hcN n hn, zero_add, ← hr, smul_eq_mul, mul_assoc]
  have lift_point (y : R) (hy : y * q = y) (hy0 : y ≠ 0) :
      ∃ r : R, x * q = r * y := by
    have hycb : y * c * b = y := by rw [mul_assoc, ← hb, hy]
    obtain ⟨r, hr⟩ := detect y (fun h => hy0 (by rw [← hycb, h, zero_mul]))
    exact ⟨r, by rw [hb, ← mul_assoc, hr, mul_assoc r, hycb]⟩
  have hxq : x * q ≠ 0 := by
    intro hz
    have hc_fix : q * c * b = q := by rw [mul_assoc, ← hb, hq.eq]
    obtain ⟨r, hr⟩ := detect q (fun h => hq0 (by rw [← hc_fix, h, zero_mul]))
    have hzero : r * q = 0 := by rwa [hb, ← mul_assoc, hr, mul_assoc r, hc_fix] at hz
    exact hxc (by rw [hr, ← mul_assoc, hzero, zero_mul])
  refine ⟨q, TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq hq hq0 ?_, hxq, lift_point⟩
  intro d hd' hqd hdq
  by_cases hd0 : d = 0
  · exact Or.inl hd0
  right
  by_contra hne
  obtain ⟨r, hr⟩ := lift_point d hdq hd0
  obtain ⟨s, hs⟩ := lift_point (q - d) (by rw [sub_mul, hq.eq, hdq])
    (sub_ne_zero.mpr (Ne.symm hne))
  apply hxq
  calc
    x * q = (x * q) * d := by rw [hr, mul_assoc, hd'.eq]
    _ = 0 := by rw [hs, mul_assoc, sub_mul, hqd, hd'.eq, sub_self, mul_zero]

private theorem right_simple (h48 : P_48 R) {q t : R} (hq : TauCeti.IsPrimitiveIdempotent q)
    (htq : t * q = t) (htJ : ∀ j ∈ J, t * j = 0)
    {a : R} (ha : t * a ≠ 0) : ∃ b : R, t * a * b = t := by
  have haJ : q * a ∉ J := fun h => ha (by rw [← htq, mul_assoc]; exact htJ _ h)
  obtain ⟨d, hd, hd0, b, hb⟩ := ZornDual.exists_idempotent_mul h48 haJ
  have hqd : q * d = d := by rw [hb, ← mul_assoc, ← mul_assoc, hq.isIdempotentElem.eq]
  have hdqd : (d * q) * d = d := by rw [mul_assoc, hqd, hd.eq]
  have hdi : IsIdempotentElem (d * q) := by
    change (d * q) * (d * q) = d * q
    rw [← mul_assoc, hdqd]
  have he : d * q = q := (hq.eq_zero_or_eq hdi
    (by rw [← mul_assoc, hqd]) (by rw [mul_assoc, hq.isIdempotentElem.eq])).resolve_left
      (fun h => hd0 (by rw [← hdqd, h, zero_mul]))
  refine ⟨b * q, ?_⟩
  calc
    t * a * (b * q) = t * (d * q) := by rw [hb]; calc
      _ = (t * q) * a * (b * q) := by rw [htq]
      _ = _ := by noncomm_ring
    _ = t := by rw [he, htq]

private theorem left_atom (hd : P_91.left R) (h48 : P_48 R)
    {q t : R} (hq : TauCeti.IsPrimitiveIdempotent q)
    (htq : t * q = t) (htJ : ∀ j ∈ J, t * j = 0) (ht : t ≠ 0) :
    IsAtom (Ideal.span {t} : Ideal R) := by
  refine ⟨fun h => ht (show t ∈ (⊥ : Ideal R) from h ▸ Ideal.mem_span_singleton_self t), fun I hI => ?_⟩
  by_contra hn
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hn
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp (hI.le hy)
  have htI : t ∉ I := fun h =>
    hI.not_ge (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr h))
  obtain ⟨c, hc, htc⟩ := exists_mul_ne_zero hd htI
  obtain ⟨b, hb⟩ := right_simple h48 hq htq htJ htc
  apply hy0
  calc
    y = a * (t * c * b) := by rw [hb, ha]
    _ = y * c * b := by rw [← ha]; noncomm_ring
    _ = 0 := by rw [hc _ hy, zero_mul]

private theorem column_mul_eq (hd : P_91.left R) (h48 : P_48 R)
    {q t : R} (hq : TauCeti.IsPrimitiveIdempotent q)
    (htq : t * q = t) (htJ : ∀ j ∈ J, t * j = 0) (ht : t ≠ 0)
    {B : Ideal R} (hB : ∀ x ∈ B, x * q = 0) (f : B →ₗ[R] R)
    (hf : ∀ x, f x * q = f x) :
    ∃ v : R, v * q = v ∧ (1 - q) * v = v ∧ ∀ x : B, (x : R) * v = f x := by
  let con : B →ₗ[R] R := B.subtype - f
  have htG : t ∉ con.range := by
    rintro ⟨x, hxt⟩
    change (x : R) - f x = t at hxt
    have hfx : -f x = t := by
      have hh := congrArg (· * q) hxt
      rwa [sub_mul, hB _ x.property, hf, zero_sub, htq] at hh
    exact ht (by
      have hx : (x : R) = 0 := by rw [← hfx] at hxt; exact sub_left_inj.mp (hxt.trans (zero_sub _).symm)
      have hzero : x = 0 := Subtype.ext hx
      rw [← hfx, hzero, map_zero, neg_zero])
  obtain ⟨c, hc, htc⟩ := exists_mul_ne_zero hd htG
  obtain ⟨d, htd⟩ := right_simple h48 hq htq htJ htc
  let a := q * c * d * q
  have hqa := hq.isIdempotentElem.eq
  have hal : q * a = a := by
    change q * (q * c * d * q) = q * c * d * q
    calc
      _ = (q * q) * c * d * q := by noncomm_ring
      _ = _ := by rw [hqa]
  have har : a * q = a := by dsimp [a]; rw [mul_assoc (q * c * d), hqa]
  have hta : t * a = t := by
    calc
      _ = (t * q) * c * d * q := by dsimp [a]; noncomm_ring
      _ = t := by rw [htq, htd, htq]
  have hlo := isLocalIdempotent_of_isPrimitiveIdempotent
    (fun z hz => by
      obtain ⟨f, hf, hf', hf0⟩ := h48 (Ideal.span {z})
        (fun h => hz (h (Ideal.mem_span_singleton_self z)))
      exact ⟨f, hf', hf, hf0⟩) hq
  obtain ⟨w, hwL, hwR, hwa, -⟩ :=
    (hlo.mem_jacobson_or_isUnit a hal har).resolve_left (fun h => ht (hta ▸ htJ a h))
  refine ⟨(1 - q) * c * d * w, ?_, ?_, ?_⟩
  · rw [mul_assoc, hwR]
  · have hh : (1 - q) * (1 - q) = 1 - q := by
      calc
        _ = 1 - q - q + q * q := by noncomm_ring
        _ = _ := by rw [hqa]; abel
    calc
      _ = ((1 - q) * (1 - q)) * c * d * w := by noncomm_ring
      _ = _ := by rw [hh]
  intro x
  have hxc : (x : R) * c = f x * c := by
    have he := hc (con x) (LinearMap.mem_range_self con x)
    change ((x : R) - f x) * c = 0 at he
    rwa [sub_mul, sub_eq_zero] at he
  have hx1 : (x : R) * (1 - q) = x := by rw [mul_sub, mul_one, hB _ x.property, sub_zero]
  calc
    _ = ((x : R) * (1 - q)) * c * d * w := by noncomm_ring
    _ = f x * c * d * w := by rw [hx1, hxc]
    _ = f x * (a * w) := by
      dsimp [a]
      calc
        _ = f x * q * c * d * (q * w) := by rw [hf, hwL]
        _ = _ := by noncomm_ring
    _ = f x := by rw [hwa, hf]

private def columnAnn (q : R) : Ideal R where
  carrier := {x | x * q = x ∧ ∀ j ∈ J, j * x = 0}
  zero_mem' := ⟨zero_mul _, fun j _ => mul_zero j⟩
  add_mem' hx hy := ⟨by rw [add_mul, hx.1, hy.1], fun j hj => by
    rw [mul_add, hx.2 j hj, hy.2 j hj, add_zero]⟩
  smul_mem' r x hx := ⟨by change r * x * q = r * x; rw [mul_assoc, hx.1],
    fun j hj => by
      change j * (r * x) = 0
      rw [← mul_assoc, hx.2 _ (Ideal.mul_mem_right _ _ hj)]⟩

private theorem columnTorsion (q : R) : Module.IsTorsionBySet R (columnAnn q) (J : Set R) :=
  fun x j => Subtype.ext (x.property.2 j j.property)

private theorem extends_ideal (hd : P_91.left R) (h48 : P_48 R)
    {q t : R} (hq : TauCeti.IsPrimitiveIdempotent q)
    (htq : t * q = t) (htJ : ∀ j ∈ J, t * j = 0) (ht : t ≠ 0)
    (K : Ideal R) (hK : J ≤ K) (f : K →ₗ[R] R)
    (hf : ∀ x, f x ∈ columnAnn q) (hfJ : ∀ x : K, (x : R) ∈ J → f x = 0) :
    ∃ v ∈ columnAnn q, ∀ x : K, (x : R) * v = f x := by
  let B : Ideal R := K ⊓ (LinearMap.mulRight R q).ker
  let fB : B →ₗ[R] R := f ∘ₗ Submodule.inclusion inf_le_left
  obtain ⟨v, hvq, hvcomp, hv⟩ := column_mul_eq hd h48 hq htq htJ ht
    (B := B) (fun _ hx => hx.2) fB (fun x => (hf (Submodule.inclusion inf_le_left x)).1)
  have hvJ (j : R) (hj : j ∈ J) : j * v = 0 := by
    have hjc : j * (1 - q) ∈ J := Ideal.mul_mem_right _ _ hj
    have hjq : j * (1 - q) * q = 0 := by
      rw [mul_assoc, sub_mul, one_mul, hq.isIdempotentElem.eq, sub_self, mul_zero]
    have he := hv ⟨j * (1 - q), hK hjc, hjq⟩
    change j * (1 - q) * v = f ⟨j * (1 - q), hK hjc⟩ at he
    rwa [mul_assoc, hvcomp, hfJ _ hjc] at he
  let g : K →ₗ[R] R := f - (LinearMap.mulRight R v) ∘ₗ K.subtype
  have hg (x : K) : g x = f x - (x : R) * v := rfl
  have hgcol (x : K) : g x ∈ columnAnn q :=
    (columnAnn q).sub_mem (hf x) ((columnAnn q).mul_mem_left _ ⟨hvq, hvJ⟩)
  have hgJ (x : K) (hx : (x : R) ∈ J) : g x = 0 := by
    rw [hg, hfJ _ hx, hvJ _ hx, sub_zero]
  have hgzero (x : K) (hx : (x : R) * q ∈ J) : g x = 0 := by
    have hxqK := hK hx
    let xq : K := ⟨(x : R) * q, hxqK⟩
    have he : (↑(x - xq) : R) * q = 0 := by
      change ((x : R) - (x : R) * q) * q = 0
      rw [sub_mul, mul_assoc (x : R), hq.isIdempotentElem.eq, sub_self]
    have h := hv ⟨x - xq, (x - xq).property, he⟩
    have hgz : g (x - xq) = 0 := sub_eq_zero.mpr h.symm
    rw [map_sub, hgJ xq hx, sub_zero] at hgz
    exact hgz
  by_cases hall : ∀ x : K, (x : R) * q ∈ J
  · exact ⟨v, ⟨hvq, hvJ⟩, fun x => (sub_eq_zero.mp (hgzero x (hall x))).symm⟩
  push Not at hall
  obtain ⟨x, hx⟩ := hall
  let π := Ideal.Quotient.mk J
  have hxπ : π ((x : R) * q) ≠ 0 := fun h => hx (Ideal.Quotient.eq_zero_iff_mem.mp h)
  have hlo := isLocalIdempotent_of_isPrimitiveIdempotent
    (fun z hz => by
      obtain ⟨e, he, hei, he0⟩ := h48 (Ideal.span {z})
        (fun h => hz (h (Ideal.mem_span_singleton_self z)))
      exact ⟨e, hei, he, he0⟩) hq
  have hspan : (Ideal.span {π ((x : R) * q)} : Ideal A) ≤ Ideal.span {π q} := by
    apply Ideal.span_le.mpr
    simp only [Set.singleton_subset_iff, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have heq : (Ideal.span {π ((x : R) * q)} : Ideal A) = Ideal.span {π q} := by
    by_contra hn
    have hh := hlo.isAtom_span_quotient.2 _ (lt_of_le_of_ne hspan hn)
    exact hxπ (show π ((x : R) * q) ∈ (⊥ : Ideal A) from hh ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp
    (show π q ∈ (Ideal.span {π ((x : R) * q)} : Ideal A) from
      heq ▸ Ideal.mem_span_singleton_self _)
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  let x₀ : K := s • x
  have hx₀ : (x₀ : R) * q - q ∈ J := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change π (s * (x : R) * q - q) = 0
    rw [map_sub, mul_assoc s, map_mul, hr, sub_self]
  refine ⟨v + g x₀, (columnAnn q).add_mem ⟨hvq, hvJ⟩ (hgcol x₀), fun y => ?_⟩
  have hy : (↑(y - (y : R) • x₀) : R) * q ∈ J := by
    change ((y : R) - (y : R) * (x₀ : R)) * q ∈ J
    have h := Ideal.mul_mem_left J (y : R) hx₀
    rw [mul_sub, ← mul_assoc] at h
    simpa [sub_mul] using (Ring.jacobson R).neg_mem h
  have hgy := hgzero _ hy
  rw [map_sub, map_smul] at hgy
  have hgyeq : g y = (y : R) * g x₀ := sub_eq_zero.mp hgy
  rw [hg] at hgyeq
  rw [mul_add, ← hgyeq]
  abel

private theorem columnBaer (hd : P_91.left R) (h48 : P_48 R)
    {q t : R} (hq : TauCeti.IsPrimitiveIdempotent q)
    (htq : t * q = t) (htJ : ∀ j ∈ J, t * j = 0) (ht : t ≠ 0) :
    let _ := (columnTorsion q).module
    Module.Baer A (columnAnn q) := by
  let _ := (columnTorsion q).module
  change Module.Baer A (columnAnn q)
  intro K' f
  let K := preimageIdeal J K'
  let πK : K →ₗ[R] K'.restrictScalars R :=
    { toFun := fun x => ⟨Ideal.Quotient.mk J x, x.property⟩
      map_add' := fun x y => Subtype.ext (map_add _ _ _)
      map_smul' := fun x y => Subtype.ext (map_mul _ _ _) }
  let fK : K →ₗ[R] R :=
    (columnAnn q).subtype ∘ₗ (f.restrictScalars R) ∘ₗ πK
  have hfJ (x : K) (hx : (x : R) ∈ J) : fK x = 0 := by
    have he : πK x = 0 := Subtype.ext (Ideal.Quotient.eq_zero_iff_mem.mpr hx)
    change (↑((f.restrictScalars R) (πK x)) : R) = 0
    rw [he]
    change (↑(f 0) : R) = 0
    rw [map_zero]
    rfl
  obtain ⟨v, hv, he⟩ := extends_ideal hd h48 hq htq htJ ht K
    (le_preimageIdeal K') fK (fun x => (f (πK x)).property) hfJ
  refine ⟨LinearMap.toSpanSingleton A (columnAnn q) ⟨v, hv⟩, ?_⟩
  intro a ha
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
  exact Subtype.ext (he ⟨r, ha⟩)

private theorem cut_to_radical_ann (hT : P_97.left R)
    {M : Type u} [AddCommGroup M] [Module R M] {f : M →ₗ[R] R} (hf : f ≠ 0) :
    ∃ a : R, (∃ m, f m * a ≠ 0) ∧ ∀ m j, j ∈ J → f m * a * j = 0 := by
  classical
  by_contra! h
  have h1 : ∃ m, f m * 1 ≠ 0 := by
    by_contra! hz
    exact hf (LinearMap.ext fun m => by simpa using hz m)
  let State := {a : R // ∃ m, f m * a ≠ 0}
  have step (a : State) : ∃ j ∈ J, ∃ m, f m * (a.val * j) ≠ 0 := by
    obtain ⟨m, j, hj, hne⟩ := h a a.property
    exact ⟨j, hj, m, by rwa [← mul_assoc]⟩
  choose j hj hj' using step
  let seq : ℕ → State := Nat.rec ⟨1, h1⟩ (fun _ a => ⟨a * j a, hj' a⟩)
  let word (n : ℕ) := (List.ofFn fun i : Fin n => j (seq i)).prod
  have hw (n : ℕ) : (seq n).val = word n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (seq n).val * j (seq n) = word (n + 1)
      rw [ih, show word (n + 1) = word n * j (seq n) by
        unfold word
        rw [List.ofFn_succ']
        simp]
  obtain ⟨n, hn⟩ := hT (fun n => j (seq n)) (fun k => hj (seq k))
  obtain ⟨m, hm⟩ := (seq (n + 1)).property
  exact hm (by rw [hw (n + 1), show word (n + 1) = 0 from hn, mul_zero])

private theorem simple_image (hd : P_91.left R) (h48 : P_48 R) (hT : P_97.left R)
    {M : Type u} [AddCommGroup M] [Module R M] {f : M →ₗ[R] R} (hf : f ≠ 0) :
    ∃ (q t : R) (g : M →ₗ[R] (Ideal.span {t} : Ideal R)),
      TauCeti.IsPrimitiveIdempotent q ∧ t * q = t ∧ (∀ j ∈ J, t * j = 0) ∧
        t ≠ 0 ∧ IsSimpleModule R (Ideal.span {t} : Ideal R) ∧ Function.Surjective g := by
  classical
  obtain ⟨a, ⟨m₀, hm₀⟩, h⟩ := cut_to_radical_ann hT hf
  let x := f m₀ * a
  obtain ⟨q, hq, hxq, hpoint⟩ := selector hd h48 hm₀ (h m₀)
  let t := x * q
  have hq' := hq.isIdempotentElem.eq
  have htq : t * q = t := by dsimp [t]; rw [mul_assoc, hq']
  have htJ : ∀ j ∈ J, t * j = 0 := fun j hj => by
    dsimp [t, x]; rw [mul_assoc (f m₀ * a)]
    exact h m₀ _ (Ideal.mul_mem_left _ _ hj)
  have htSimple := isSimpleModule_iff_isAtom.mpr (left_atom hd h48 hq htq htJ hxq)
  let g₀ := LinearMap.mulRight R (a * q) ∘ₗ f
  have gq (m : M) : g₀ m * q = g₀ m := by
    change f m * (a * q) * q = _
    rw [mul_assoc (f m), mul_assoc a, hq']
    rfl
  have gJ (m : M) (j : R) (hj : j ∈ J) : g₀ m * j = 0 := by
    change f m * (a * q) * j = 0
    rw [← mul_assoc (f m), mul_assoc (f m * a)]
    exact h m _ (Ideal.mul_mem_left _ _ hj)
  have gin (m : M) : g₀ m ∈ (Ideal.span {t} : Ideal R) := by
    by_cases hz : g₀ m = 0
    · simp [hz]
    obtain ⟨r, hr⟩ := hpoint (g₀ m) (gq m) hz
    have hle : (Ideal.span {t} : Ideal R) ≤ Ideal.span {g₀ m} :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_span_singleton'.mpr ⟨r, hr.symm⟩))
    have hAtom := left_atom hd h48 hq (gq m) (gJ m) hz
    rw [show (Ideal.span {t} : Ideal R) = Ideal.span {g₀ m} from
      eq_of_le_of_not_lt hle (fun hlt => hxq (show t ∈ (⊥ : Ideal R) from
        hAtom.2 _ hlt ▸ Ideal.mem_span_singleton_self t))]
    exact Ideal.mem_span_singleton_self _
  let g := g₀.codRestrict _ gin
  refine ⟨q, t, g, hq, htq, htJ, hxq, htSimple, ?_⟩
  intro y
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp y.property
  refine ⟨r • m₀, Subtype.ext ?_⟩
  change g₀ (r • m₀) = y
  rw [map_smul]
  change r * (f m₀ * (a * q)) = y
  rw [← mul_assoc (f m₀)]
  exact hr

private theorem quotient_max (hd : P_91.left R) (h48 : P_48 R) (hT : P_97.left R) :
    P_148.left A := by
  classical
  intro M _ _ _
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  let U := Submodule.span A {m}
  let toU : A →ₗ[A] U := LinearMap.toSpanSingleton A M m |>.codRestrict U
    (fun a => Submodule.smul_mem U a (Submodule.subset_span (Set.mem_singleton m)))
  have htoU : Function.Surjective toU := by
    intro x
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp x.property
    exact ⟨a, Subtype.ext ha⟩
  let : Module.Finite A U := Module.Finite.of_surjective toU htoU
  have hUne : Nontrivial U := ⟨⟨⟨m, Submodule.subset_span (Set.mem_singleton m)⟩, 0,
    fun h => hm (congrArg Subtype.val h)⟩⟩
  obtain htop | ⟨L, hL, -⟩ := eq_top_or_exists_le_coatom (⊥ : Submodule A U)
  · exact (bot_ne_top htop).elim
  let S := U ⧸ L
  let : Module R S := Module.compHom S (Ideal.Quotient.mk J)
  let F : R →ₗ[R] S :=
    { toFun := fun r => L.mkQ (toU (Ideal.Quotient.mk J r))
      map_add' := fun x y => by simp
      map_smul' := fun r x => by
        change L.mkQ (toU (Ideal.Quotient.mk J (r * x))) =
          Ideal.Quotient.mk J r • L.mkQ (toU (Ideal.Quotient.mk J x))
        rw [map_mul, ← smul_eq_mul, map_smul, map_smul] }
  have hF : Function.Surjective F :=
    L.mkQ_surjective.comp (htoU.comp Ideal.Quotient.mk_surjective)
  have hS : Nontrivial S := Submodule.Quotient.nontrivial_iff.mpr hL.1
  have hker : (1 : R) ∉ F.ker := by
    intro h
    obtain ⟨s, hs⟩ := exists_ne (0 : S)
    obtain ⟨r, rfl⟩ := hF s
    exact hs (by rw [← mul_one r, ← smul_eq_mul, map_smul, (show F 1 = 0 from h), smul_zero])
  obtain ⟨b, hb, hbne⟩ := exists_mul_ne_zero hd hker
  let v : S →ₗ[R] R := (F.ker.liftQ (LinearMap.mulRight R b) (fun x hx => hb x hx)) ∘ₗ
    (F.quotKerEquivOfSurjective hF).symm.toLinearMap
  have hv : v ≠ 0 := by
    intro h
    have hh := DFunLike.congr_fun h (F 1)
    change v (F 1) = 0 at hh
    have hq : (F.quotKerEquivOfSurjective hF).symm (F 1) = F.ker.mkQ 1 := by
      apply (F.quotKerEquivOfSurjective hF).injective
      simp
    apply hbne
    change F.ker.liftQ (LinearMap.mulRight R b) (fun x hx => hb x hx)
      ((F.quotKerEquivOfSurjective hF).symm (F 1)) = 0 at hh
    rw [hq] at hh
    exact hh
  obtain ⟨q, t, g, hq, htq, htJ, ht, htS, hg⟩ := simple_image hd h48 hT hv
  let : IsSimpleModule R (Ideal.span {t} : Ideal R) := htS
  have hcol : (Ideal.span {t} : Ideal R) ≤ columnAnn q := by
    apply Ideal.span_le.mpr
    refine Set.singleton_subset_iff.mpr ⟨htq, fun j hj => ?_⟩
    exact jacobson_mul_socle_eq_zero hj
      (le_socle_of_isSemisimpleModule _ (Ideal.mem_span_singleton_self t))
  let := (columnTorsion q).module
  let gR : S →ₗ[R] columnAnn q := Submodule.inclusion hcol ∘ₗ g
  let gA : S →ₗ[A] columnAnn q :=
    { toFun := gR
      map_add' := gR.map_add
      map_smul' := fun a x => by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
        exact gR.map_smul r x }
  obtain ⟨w, hw⟩ := (columnBaer hd h48 hq htq htJ ht).extension_property
    U.subtype U.subtype_injective (gA ∘ₗ L.mkQ)
  have hw' : ∃ z, w z ≠ 0 := by
    obtain ⟨s, hs⟩ := hg ⟨t, Ideal.mem_span_singleton_self t⟩
    obtain ⟨z, rfl⟩ := L.mkQ_surjective s
    refine ⟨z, ?_⟩
    have h := DFunLike.congr_fun hw z
    change w z = gA (L.mkQ z) at h
    rw [h]
    intro hh
    have he := congrArg Subtype.val hh
    change (↑(g (L.mkQ z)) : R) = 0 at he
    exact ht (by simpa only [hs] using he)
  let : Module R M := Module.compHom M (Ideal.Quotient.mk J)
  let vM : M →ₗ[R] R :=
    { toFun := fun x => (w x : R)
      map_add' := fun x y => congrArg Subtype.val (w.map_add x y)
      map_smul' := fun r x => congrArg Subtype.val (w.map_smul (Ideal.Quotient.mk J r) x) }
  have hvM : vM ≠ 0 := by
    obtain ⟨z, hz⟩ := hw'
    intro hh
    apply hz
    apply Subtype.ext
    exact DFunLike.congr_fun hh z
  obtain ⟨q', t', g', -, -, -, -, hS', hg'⟩ := simple_image hd h48 hT hvM
  let : IsSimpleModule R (Ideal.span {t'} : Ideal R) := hS'
  have hc := LinearMap.isCoatom_ker_of_surjective hg'
  let e := compHomSubmoduleOrderIsoOfSurjective (Ideal.Quotient.mk J)
    Ideal.Quotient.mk_surjective M
  exact ⟨e g'.ker, (e.isCoatom_iff g'.ker).mpr hc⟩

end DualSemipotentMax

variable {R : Type u} [Ring R]

/-- Left dual semipotent rings with left T-nilpotent radical are left max. -/
@[dart_ring_theorem]
theorem T_102297 : P_91.left R ∧ P_48 R ∧ P_97.left R → P_148.left R := by
  rintro ⟨hd, h48, hT⟩
  exact MarkovMaxPI.P_148_left_of_quotient_jacobson
    (DualSemipotentMax.quotient_max hd h48 hT) hT

/-- For a left dual semipotent ring, the left max property is equivalent to left
T-nilpotence of its Jacobson radical. -/
theorem T_102297_iff (hd : P_91.left R) (h48 : P_48 R) :
    P_148.left R ↔ P_97.left R :=
  ⟨T_388_mirror, fun hT => T_102297 ⟨hd, h48, hT⟩⟩

/-- The opposite-ring version of `T_102297`. -/
theorem T_102297_right : P_91.right R ∧ P_48 R ∧ P_97.right R → P_148.right R := by
  rintro ⟨hd, h48, hT⟩
  exact T_102297 (R := Rᵐᵒᵖ) ⟨hd, P_48.symmetric h48, hT⟩

end DartLean
