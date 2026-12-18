module

public import DartLean.RingProperties.P_44.Def
public import DartLean.Slop.Injectivity.FIInjectiveDisjointSup
public import DartLean.Slop.Regular.BiregularPatching
public import DartLean.Slop.Regular.OreIBN
public import DartLean.Slop.RingProperties.P_47.Def
public import DartLean.RingProperties.P_80.Def
public import DartLean.Slop.RingTheorems.T_100446

@[expose] public section

/-! # Left FI-injective exchange rings without IBN are left self-injective

More precisely (`injective_or_exists_isLocalRing`), a left FI-injective exchange ring is left
self-injective or has a local quotient ring.  A local ring has IBN, and IBN pulls back along ring
homomorphisms.

1. Let `S` be the set of `x` such that for every left ideal `I` and every `φ : I → R` the map
   `i ↦ φ(i) x` is right multiplication by an element of `R`.  It is a two-sided ideal
   (`extIdeal`), and `1 ∈ S` says that `R` is left self-injective.
2. If `f` is an idempotent in `R (1 - f) R` then `f ∈ S` (`mem_extIdeal`).  Some finite list of
   elements `x` with `x f = 0` has zero common left annihilator.  A map `ψ` into `R f` is
   extended one list element at a time (`exists_mul_of_list`): FI-injectivity extends the
   projection onto `R f` along the graph `{k x - ψ(k)}`.
3. If `S ≠ R`, let `M ⊇ S` be a maximal two-sided ideal and `p` an idempotent with `1 - p ∉ M`.
   Then `p ∈ R (1 - p) R + M`, and the exchange property gives `p = g + g'` with `g' ∈ M` and `g`
   an idempotent in `R (1 - p) R ⊆ R (1 - g) R`.  So `g ∈ S ⊆ M` and `p ∈ M`
   (`mem_or_one_sub_mem`).
4. Hence for every `a` the class of `a` or of `1 - a` in `R / M` is right invertible, and `R / M`
   is local.

No published source is known; this is this project's own proof.
-/

namespace DartLean

universe u

variable {R : Type u} [Ring R]

namespace ExchangeFINonIBN

variable (R) in
/-- The elements `x` for which every `i ↦ φ i * x` is a right multiplication. -/
def extIdeal : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {x | ∀ (I : Ideal R) (φ : I →ₗ[R] R), ∃ c : R, ∀ i : I, φ i * x = i * c}
    (fun _ _ => ⟨0, by simp⟩)
    (fun {x y} hx hy I φ => by
      obtain ⟨c, hc⟩ := hx I φ
      obtain ⟨d, hd⟩ := hy I φ
      exact ⟨c + d, fun i => by rw [mul_add, mul_add, hc, hd]⟩)
    (fun {x} hx I φ => by
      obtain ⟨c, hc⟩ := hx I φ
      exact ⟨-c, fun i => by rw [mul_neg, mul_neg, hc]⟩)
    (fun {x y} hy I φ => by
      obtain ⟨c, hc⟩ := hy I ((LinearMap.mulRight R x).comp φ)
      exact ⟨c, fun i => by rw [← mul_assoc]; exact hc i⟩)
    (fun {x y} hx I φ => by
      obtain ⟨c, hc⟩ := hx I φ
      exact ⟨c * y, fun i => by rw [← mul_assoc, ← mul_assoc, hc]⟩)

theorem mem_extIdeal_iff {x : R} : x ∈ extIdeal R ↔
    ∀ (I : Ideal R) (φ : I →ₗ[R] R), ∃ c : R, ∀ i : I, φ i * x = i * c :=
  TwoSidedIdeal.mem_mk' ..

/-- The elements `y` killed on the left by the common left annihilator of a finite list of
elements `x` with `x * f = 0`. -/
def listIdeal (f : R) : TwoSidedIdeal R :=
  TwoSidedIdeal.mk' {y | ∃ l : List R, (∀ x ∈ l, x * f = 0) ∧
      ∀ r : R, (∀ x ∈ l, r * x = 0) → r * y = 0}
    ⟨[], by simp, by simp⟩
    (by
      rintro x y ⟨l, hl, hx⟩ ⟨m, hm, hy⟩
      refine ⟨l ++ m, fun z hz => (List.mem_append.mp hz).elim (hl z) (hm z), fun r hr => ?_⟩
      rw [mul_add, hx r fun z hz => hr z (List.mem_append_left _ hz),
        hy r fun z hz => hr z (List.mem_append_right _ hz), add_zero])
    (by
      rintro x ⟨l, hl, hx⟩
      exact ⟨l, hl, fun r hr => by rw [mul_neg, hx r hr, neg_zero]⟩)
    (by
      rintro x y ⟨l, hl, hy⟩
      refine ⟨l.map (x * ·), ?_, fun r hr => ?_⟩
      · intro z hz
        obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
        rw [mul_assoc, hl w hw, mul_zero]
      · rw [← mul_assoc]
        exact hy _ fun z hz => by
          rw [mul_assoc]; exact hr _ (List.mem_map.mpr ⟨z, hz, rfl⟩))
    (by
      rintro x y ⟨l, hl, hx⟩
      exact ⟨l, hl, fun r hr => by rw [← mul_assoc, hx r hr, zero_mul]⟩)

theorem mem_listIdeal_iff {f y : R} : y ∈ listIdeal f ↔ ∃ l : List R, (∀ x ∈ l, x * f = 0) ∧
    ∀ r : R, (∀ x ∈ l, r * x = 0) → r * y = 0 :=
  TwoSidedIdeal.mem_mk' ..

theorem one_sub_mem_listIdeal {f : R} (hf : IsIdempotentElem f) : 1 - f ∈ listIdeal f :=
  mem_listIdeal_iff.mpr ⟨[1 - f], by simp [sub_mul, hf.eq], fun r hr => hr _ (by simp)⟩

theorem listIdeal_mono {f g : R} (h : f * g = g) : listIdeal f ≤ listIdeal g := fun y hy => by
  obtain ⟨l, hl, hy⟩ := mem_listIdeal_iff.mp hy
  exact mem_listIdeal_iff.mpr
    ⟨l, fun x hx => by rw [← h, ← mul_assoc, hl x hx, zero_mul], hy⟩

/-- In a left FI-injective ring, a map into `R f` that vanishes on the common left annihilator of
finitely many `x` with `x * f = 0` is a right multiplication. -/
theorem exists_mul_of_list (hFI : P_108.left R) {f : R} (hf : IsIdempotentElem f) (K : Ideal R) :
    ∀ l : List R, (∀ x ∈ l, x * f = 0) → ∀ ψ : K →ₗ[R] R, (∀ k, ψ k * f = ψ k) →
      (∀ k : K, (∀ x ∈ l, (k : R) * x = 0) → ψ k = 0) → ∃ c : R, ∀ k : K, ψ k = k * c := by
  intro l
  induction l with
  | nil => exact fun _ ψ _ h => ⟨0, fun k => by rw [mul_zero]; exact h k (by simp)⟩
  | cons x l ih =>
    intro hl ψ hψf hψ
    have hxf : x * f = 0 := hl x (by simp)
    -- the graph over the elements killing `l`
    let N : Submodule R K :=
      { carrier := {k | ∀ y ∈ l, (k : R) * y = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb y hy => by
          rw [Submodule.coe_add, add_mul, ha y hy, hb y hy, add_zero]
        smul_mem' := fun r a ha y hy => by
          rw [Submodule.coe_smul, smul_eq_mul, mul_assoc, ha y hy, mul_zero] }
    let g : K →ₗ[R] R := (LinearMap.mulRight R x).comp K.subtype - ψ
    have hg : ∀ k : K, g k = k * x - ψ k := fun _ => rfl
    have hdisj : Disjoint (N.map g) (Ideal.span {f}) := by
      rw [Submodule.disjoint_def]
      rintro _ ⟨k, hk, rfl⟩ hz
      obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hz
      have h1 : g k * f = g k := by rw [← hr, mul_assoc, hf.eq]
      have h2 : g k * f = -ψ k := by
        rw [hg, sub_mul, mul_assoc, hxf, mul_zero, zero_sub, hψf]
      have hkx : (k : R) * x = 0 := by
        have := h1.symm.trans h2
        rwa [hg, sub_eq_neg_self] at this
      have h3 : ψ k = 0 := hψ k fun y hy => by
        rcases List.mem_cons.mp hy with rfl | hy
        exacts [hkx, hk y hy]
      rw [hg, hkx, h3, sub_zero]
    obtain ⟨a, ha, hfa⟩ := FIInjective.exists_mul_of_disjoint hFI hdisj
      (Submodule.fg_span_singleton f)
    have hfa : f * a = f := hfa f (Ideal.mem_span_singleton_self f)
    have hval : ∀ k : K, k ∈ N → (k : R) * (x * a * f) = ψ k := fun k hk => by
      have h1 := ha _ ⟨k, hk, rfl⟩
      rw [hg, sub_mul, sub_eq_zero] at h1
      calc (k : R) * (x * a * f) = k * x * a * f := by noncomm_ring
        _ = ψ k * f * a * f := by rw [h1, hψf]
        _ = ψ k := by rw [mul_assoc _ f a, hfa, hψf, hψf]
    obtain ⟨c, hc⟩ := ih (fun y hy => hl y (List.mem_cons_of_mem _ hy))
      (ψ - (LinearMap.mulRight R (x * a * f)).comp K.subtype)
      (fun k => by
        change (ψ k - k * (x * a * f)) * f = ψ k - k * (x * a * f)
        rw [sub_mul, hψf, mul_assoc, mul_assoc _ f f, hf.eq])
      (fun k hk => by
        change ψ k - k * (x * a * f) = 0
        rw [hval k hk, sub_self])
    refine ⟨x * a * f + c, fun k => ?_⟩
    have h1 : ψ k - k * (x * a * f) = k * c := hc k
    rw [mul_add, ← h1, add_sub_cancel]

/-- An idempotent `f ∈ R (1 - f) R` lies in `extIdeal R`. -/
theorem mem_extIdeal (hFI : P_108.left R) {f : R} (hf : IsIdempotentElem f)
    (h : f ∈ listIdeal f) : f ∈ extIdeal R := by
  obtain ⟨l, hl, hlf⟩ := mem_listIdeal_iff.mp h
  refine mem_extIdeal_iff.mpr fun I φ => ?_
  refine exists_mul_of_list hFI hf I ((1 - f) :: l) ?_ ((LinearMap.mulRight R f).comp φ) ?_ ?_
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [sub_mul, one_mul, hf.eq, sub_self]
    · exact hl x hx
  · intro k
    change φ k * f * f = φ k * f
    rw [mul_assoc, hf.eq]
  · intro k hk
    have h1 : (k : R) * (1 - f) = 0 := hk _ (by simp)
    have h2 : (k : R) * f = 0 := hlf _ fun x hx => hk x (List.mem_cons_of_mem _ hx)
    have h3 : k = 0 := Subtype.ext (by
      rw [mul_sub, mul_one, h2, sub_zero] at h1
      exact h1)
    rw [h3, map_zero]

theorem mem_or_one_sub_mem (hFI : P_108.left R) (hex : P_47 R) {M : TwoSidedIdeal R}
    (hM : IsCoatom M) (hS : extIdeal R ≤ M) {p : R} (hp : IsIdempotentElem p) :
    p ∈ M ∨ 1 - p ∈ M := by
  by_cases hpM : 1 - p ∈ M
  · exact .inr hpM
  left
  have htop : listIdeal p ⊔ M = ⊤ := hM.2 _ (lt_of_le_of_ne le_sup_right fun h =>
    hpM (h ▸ TwoSidedIdeal.mem_sup_left (one_sub_mem_listIdeal hp)))
  obtain ⟨a, ha, t, ht, hat⟩ := TwoSidedIdeal.mem_sup.mp
    (htop ▸ TwoSidedIdeal.mem_top R : p ∈ listIdeal p ⊔ M)
  have hsum : p * a * p + (p * t * p + (1 - p)) = 1 := by
    calc _ = p * (a + t) * p + (1 - p) := by noncomm_ring
      _ = 1 := by rw [hat, hp.eq, hp.eq]; abel
  obtain ⟨r, s, hP, -, hPQ⟩ := hex _ _ hsum
  set P := p * a * p * r with hPdef
  have hpP : p * P = P := by simp only [hPdef, ← mul_assoc, hp.eq]
  have hg : IsIdempotentElem (P * p) := by
    change P * p * (P * p) = P * p
    rw [mul_assoc, ← mul_assoc p, hpP, ← mul_assoc, hP.eq]
  have hgM : P * p ∈ M := by
    refine hS (mem_extIdeal hFI hg (listIdeal_mono (f := p) ?_ ?_))
    · rw [← mul_assoc, hpP]
    · exact (listIdeal p).mul_mem_right _ _ ((listIdeal p).mul_mem_right _ _
        ((listIdeal p).mul_mem_right _ _ ((listIdeal p).mul_mem_left _ _ ha)))
  have hrest : p - P * p = p * t * p * s * p := by
    have h1 : (p * t * p + (1 - p)) * s = 1 - P := eq_sub_of_add_eq' hPQ
    have h2 : p * (1 - p) = 0 := by rw [mul_sub, mul_one, hp.eq, sub_self]
    calc p - P * p = p * p - p * P * p := by rw [hp.eq, hpP]
      _ = p * (1 - P) * p := by noncomm_ring
      _ = (p * p * t * p + p * (1 - p)) * s * p := by rw [← h1]; noncomm_ring
      _ = p * t * p * s * p := by rw [h2, hp.eq, add_zero]
  have := M.add_mem hgM (hrest ▸ M.mul_mem_right _ _ (M.mul_mem_right _ _ (M.mul_mem_right _ _
    (M.mul_mem_left _ _ ht))) : p - P * p ∈ M)
  rwa [add_sub_cancel] at this

/-- If `d` or `1 - d` is right invertible for every `d`, the ring is local. -/
theorem isLocalRing_of_right_inv {D : Type*} [Ring D] [Nontrivial D]
    (h : ∀ d : D, (∃ z, d * z = 1) ∨ ∃ z, (1 - d) * z = 1) : IsLocalRing D := by
  have idem : ∀ e z : D, IsIdempotentElem e → e * z = 1 → e = 1 := fun e z he hz => by
    calc e = e * (e * z) := by rw [hz, mul_one]
      _ = 1 := by rw [← mul_assoc, he.eq, hz]
  have unit : ∀ x y : D, x * y = 1 → IsUnit x := fun x y hxy => by
    have hyx : IsIdempotentElem (y * x) := by
      change y * x * (y * x) = y * x
      rw [mul_assoc, ← mul_assoc x, hxy, one_mul]
    rcases h (y * x) with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨⟨x, y, hxy, idem _ z hyx hz⟩, rfl⟩
    · have h0 : y * x = 0 := by simpa using idem _ z hyx.one_sub hz
      exact absurd (by rw [← one_mul (1 : D), ← hxy, mul_assoc, ← mul_assoc y, h0]; simp)
        (one_ne_zero (α := D))
  exact .of_isUnit_or_isUnit_one_sub_self fun a =>
    (h a).imp (fun ⟨z, hz⟩ => unit _ z hz) fun ⟨z, hz⟩ => unit _ z hz

/-- A left FI-injective exchange ring is left self-injective or has a local quotient ring. -/
theorem injective_or_exists_isLocalRing (hFI : P_108.left R) (hex : P_47 R) :
    P_80.left R ∨ ∃ M : TwoSidedIdeal R, IsLocalRing (R ⧸ M.asIdeal) := by
  by_cases hS : extIdeal R = ⊤
  · left
    refine Module.Baer.injective fun I φ => ?_
    obtain ⟨c, hc⟩ := mem_extIdeal_iff.mp (hS ▸ TwoSidedIdeal.mem_top R : (1 : R) ∈ _) I φ
    exact ⟨LinearMap.toSpanSingleton R R c, fun x hx => by simpa using (hc ⟨x, hx⟩).symm⟩
  right
  obtain ⟨M, hM, hSM⟩ := TwoSidedIdeal.exists_le_coatom hS
  refine ⟨M, ?_⟩
  let π := Ideal.Quotient.mk M.asIdeal
  have hπ : ∀ x : R, π x = 0 ↔ x ∈ M := fun x => by
    rw [Ideal.Quotient.eq_zero_iff_mem, TwoSidedIdeal.mem_asIdeal]
  have : Nontrivial (R ⧸ M.asIdeal) := ⟨⟨1, 0, fun h => hM.1
    ((TwoSidedIdeal.one_mem_iff M).mp ((hπ 1).mp (by rw [map_one, h])))⟩⟩
  refine isLocalRing_of_right_inv fun d => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective d
  obtain ⟨r, s, hp, -, hrs⟩ := hex a (1 - a) (add_sub_cancel a 1)
  rcases mem_or_one_sub_mem hFI hex hM hSM hp with h | h
  · right
    refine ⟨π s, ?_⟩
    have := congrArg π hrs
    rwa [map_add, (hπ _).mpr h, zero_add, map_mul, map_sub, map_one] at this
  · left
    refine ⟨π r, ?_⟩
    have := (hπ _).mpr h
    rw [map_sub, map_one, map_mul, sub_eq_zero] at this
    exact this.symm

end ExchangeFINonIBN

/-- A left FI-injective exchange ring without IBN is left self-injective. -/
@[dart_ring_theorem]
theorem T_102524 : P_47 R ∧ ¬ P_44 R ∧ P_108.left R → P_80.left R := fun ⟨hex, hibn, hFI⟩ => by
  refine (ExchangeFINonIBN.injective_or_exists_isLocalRing hFI hex).resolve_right ?_
  rintro ⟨M, hM⟩
  have : InvariantBasisNumber (R ⧸ M.asIdeal) := invariantBasisNumber_of_isLocalRing
  exact hibn (invariantBasisNumber_of_ringHom (Ideal.Quotient.mk M.asIdeal))

/-- The right-handed form. -/
theorem T_102524_right : P_47 R ∧ ¬ P_44 R ∧ P_108.right R → P_80.right R :=
  fun ⟨hex, hibn, hFI⟩ => T_102524 (R := Rᵐᵒᵖ)
    ⟨(P_47.symmetric_iff R).mp hex, fun h => hibn ((P_44.symmetric_iff R).mpr h), hFI⟩

end DartLean
