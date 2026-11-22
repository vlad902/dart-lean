module

public import DartLean.Slop.Rings.R_66.Bernstein
public import DartLean.Slop.Rings.R_66.Stafford
public import DartLean.Slop.Modules.Schanuel
public import DartLean.Slop.RingProperties.P_67.Meta

@[expose] public section

namespace DartLean

open Polynomial

/-! # `M₂(A₁)` is a principal left ideal ring while `A₁` is not (McConnell–Robson 7.11.7/7.11.8)

For the first Weyl algebra `S = A₁(ℚ) = R_66`:

* **Stable freeness** (`R_66.stablyFree`, M–R 7.11.4(i)): `I ⊕ S ≅ S²` for every nonzero left
  ideal `I`.  Take `f₀ ∈ I` of least `x`-order with leading coefficient `c₀(y)`; pseudo-division
  (`R_66.exists_pow_mul_mem_span`) shows `I / S f₀` is `c₀`-torsion, so every simple subquotient is
  `S / S p(y)` for an irreducible `p` (Rinehart's lemma `eq_span_of_mem_Ymap_irreducible`), and
  Schanuel's lemma walks `S f₀ ⊕ S ≅ S²` up a composition series of `I / S f₀` (finite by
  Bernstein, `R_66.isArtinian_quotient`).
* **Steinitz-type exchange** (`R_66.prod_equiv_of_ne_bot`, M–R 5.7.6 + 7.11.6): `I ⊕ J ≅ S²` for
  nonzero left ideals `I`, `J`: walk `I` up to `S` along a composition series of `S / I`, each
  simple factor being an image of the current (nonzero) second summand because `S` is simple;
  then `S ⊕ L ≅ S²` by stable freeness.
* Since `S` is hereditary (`R_66_isLeftHereditary`), every submodule of `S²` is `≅ I ⊕ J`, hence a
  quotient of `S²`; by the row-space criterion `matrix_isBezout_iff`, `M₂(S)` is left Bézout, and,
  being Noetherian, a principal left ideal ring (`R_66.isPrincipalIdealRing_matrix`).
* `S` itself is not left Bézout: Stafford's left ideal `{g | g y ∈ S x}` is not principal
  (`R_66.stafford_not_principal`). -/

namespace R_66

/-! ### Intervals of left ideals above a nonzero left ideal -/

/-- Well-founded induction on the left ideals containing a nonzero left ideal `I₀`
(`S / I₀` is Artinian). -/
theorem interval_induction {I₀ : Submodule R_66 R_66} (hI₀ : I₀ ≠ ⊥)
    {P : Submodule R_66 R_66 → Prop}
    (h : ∀ K, I₀ ≤ K → (∀ K', I₀ ≤ K' → K' < K → P K') → P K) :
    ∀ K, I₀ ≤ K → P K := by
  have hA : IsArtinian R_66 (R_66 ⧸ I₀) := isArtinian_quotient hI₀
  have key : ∀ N : Submodule R_66 (R_66 ⧸ I₀), P (N.comap I₀.mkQ) := by
    intro N
    induction N using WellFoundedLT.induction with
    | _ N ih =>
      refine h _ (fun z hz => ?_) fun K' hK' hlt => ?_
      · rw [Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero I₀).2 hz]
        exact zero_mem _
      · have hK'eq : (K'.map I₀.mkQ).comap I₀.mkQ = K' := by
          rw [Submodule.comap_map_mkQ, sup_eq_right.2 hK']
        rw [← hK'eq]
        refine ih _ (lt_of_le_of_ne ?_ fun heq => ?_)
        · rw [Submodule.map_le_iff_le_comap]; exact hlt.le
        · rw [heq] at hK'eq
          exact hlt.ne hK'eq.symm
  intro K hK
  have : (K.map I₀.mkQ).comap I₀.mkQ = K := by rw [Submodule.comap_map_mkQ, sup_eq_right.2 hK]
  rw [← this]; exact key _

/-- A maximal left ideal of the interval `[I₀, K)`: every element of `K` outside it generates
`K` modulo it. -/
theorem exists_coatom {I₀ K : Submodule R_66 R_66} (hlt : I₀ < K) :
    ∃ K', I₀ ≤ K' ∧ K' < K ∧ ∀ w ∈ K, w ∉ K' → ∀ k ∈ K, ∃ s : R_66, k - s * w ∈ K' := by
  have := R_66_isNoetherianRing
  obtain ⟨K', ⟨hK'1, hK'2⟩, hmax⟩ := (wellFounded_gt (α := Submodule R_66 R_66)).has_min
    {K' | I₀ ≤ K' ∧ K' < K} ⟨I₀, le_rfl, hlt⟩
  refine ⟨K', hK'1, hK'2, fun w hwK hw k hk => ?_⟩
  have hsup : K' ⊔ Submodule.span R_66 {w} = K := by
    by_contra hne
    have hle : K' ⊔ Submodule.span R_66 {w} ≤ K :=
      sup_le hK'2.le ((Submodule.span_singleton_le_iff_mem _ _).2 hwK)
    have hgt : K' < K' ⊔ Submodule.span R_66 {w} :=
      lt_of_le_of_ne le_sup_left fun h =>
        hw (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self w))
    exact hmax _ ⟨hK'1.trans le_sup_left, lt_of_le_of_ne hle hne⟩ hgt
  rw [← hsup] at hk
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hk
  obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hb
  exact ⟨s, by simpa [smul_eq_mul] using ha⟩

/-- `S` is simple: a nonzero left ideal cannot annihilate a simple subquotient. -/
theorem exists_mul_mul_not_mem {K' : Submodule R_66 R_66} {w : R_66} (hw : w ∉ K')
    {J : Submodule R_66 R_66} (hJ : J ≠ ⊥) : ∃ j ∈ J, ∃ s : R_66, j * s * w ∉ K' := by
  by_contra hcon
  push Not at hcon
  let T : TwoSidedIdeal R_66 := TwoSidedIdeal.mk' {r | ∀ a b : R_66, a * r * b * w ∈ K'}
    (fun a b => by simp)
    (fun hx hy a b => by rw [mul_add, add_mul, add_mul]; exact add_mem (hx a b) (hy a b))
    (fun hx a b => by rw [mul_neg, neg_mul, neg_mul]; exact neg_mem (hx a b))
    (fun {x y} hy a b => by rw [← mul_assoc]; exact hy _ b)
    (fun {x y} hx a b => by have := hx a (y * b); simpa [mul_assoc] using this)
  obtain ⟨j, hjJ, hj0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hJ
  have hjT : j ∈ T := by
    rw [TwoSidedIdeal.mem_mk']
    intro a b
    rw [mul_assoc, mul_assoc]
    exact K'.smul_mem a (by rw [← mul_assoc]; exact hcon j hjJ b)
  have hT : T = ⊤ := by
    have := R_66_isSimpleRing
    refine (IsSimpleRing.simple.eq_bot_or_eq_top T).resolve_left fun h => hj0 ?_
    rw [h] at hjT; exact hjT
  have h1 : (1 : R_66) ∈ T := hT ▸ trivial
  rw [TwoSidedIdeal.mem_mk'] at h1
  exact hw (by simpa using h1 1 1)

/-! ### Pseudo-division and stable freeness -/

theorem exists_pow_mul_mem_span {I : Submodule R_66 R_66} {f₀ : R_66} (hf₀ : f₀ ∈ I)
    (hmin : ∀ g ∈ I, g ≠ 0 → ord f₀ ≤ ord g) {c₀ : ℚ[X]}
    (hc₀ : ((adAlg ℚ y) ^ (ord f₀)) f₀ = Ymap c₀) :
    ∀ g ∈ I, ∃ k : ℕ, Ymap (c₀ ^ k) * g ∈ Submodule.span R_66 {f₀} := by
  suffices H : ∀ n, ∀ g ∈ I, ord g = n → ∃ k : ℕ, Ymap (c₀ ^ k) * g ∈ Submodule.span R_66 {f₀} from
    fun g hg => H _ g hg rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ m ih =>
    intro g hgI hgm
    rcases eq_or_ne g 0 with rfl | hg0
    · exact ⟨0, by simp⟩
    set d := ord f₀
    have hdm : d ≤ m := hgm ▸ hmin g hgI hg0
    obtain ⟨q, hq⟩ := exists_symb g
    rw [hgm] at hq
    set β : ℚ := ((m.choose (m - d) : ℕ) : ℚ) * ((-1 : ℚ) ^ (m - d) * ((m - d).factorial : ℚ))
    have hβ : β ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.sub_le m d)).ne')
      (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
    have hxf : ((adAlg ℚ y) ^ m) (x ^ (m - d) * f₀) = β • Ymap c₀ := by
      have h := adAlg_pow_mul (R := ℚ) y (m - d) d (x ^ (m - d)) f₀
        (ady_pow_succ_x_pow (m - d)) (ady_pow_ord_succ f₀)
      rw [Nat.sub_add_cancel hdm, ady_pow_x_pow, hc₀, smul_mul_assoc, one_mul, smul_smul] at h
      rw [h]
    set h : R_66 := Ymap c₀ * g - β⁻¹ • (Ymap q * (x ^ (m - d) * f₀)) with hhdef
    have hhI : h ∈ I := by
      refine sub_mem (I.smul_mem _ hgI) (Submodule.smul_of_tower_mem _ _ (I.smul_mem _ ?_))
      exact I.smul_mem _ hf₀
    have hh : ((adAlg ℚ y) ^ m) h = 0 := by
      rw [hhdef, map_sub, map_smul, ady_pow_Ymap_mul, ady_pow_Ymap_mul, hq, hxf, mul_smul_comm,
        smul_smul, inv_mul_cancel₀ hβ, one_smul, ← map_mul, ← map_mul, mul_comm, sub_self]
    obtain ⟨k, hk⟩ : ∃ k : ℕ, Ymap (c₀ ^ k) * h ∈ Submodule.span R_66 {f₀} := by
      rcases Nat.eq_zero_or_pos m with hm0 | hmpos
      · refine ⟨0, ?_⟩
        rw [hm0, pow_zero, one_apply_eq_self] at hh
        rw [hh, mul_zero]; exact zero_mem _
      · exact ih (ord h) (ord_lt hmpos hh) h hhI rfl
    refine ⟨k + 1, ?_⟩
    have heq : Ymap (c₀ ^ (k + 1)) * g =
        Ymap (c₀ ^ k) * h + (β⁻¹ • (Ymap (c₀ ^ k) * Ymap q * x ^ (m - d))) * f₀ := by
      rw [hhdef, pow_succ, map_mul, mul_sub, mul_assoc]
      simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      abel
    rw [heq]
    exact add_mem hk (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self f₀))

/-- A torsion element produces a simple factor `S / S p(y)`. -/
theorem exists_irreducible_of_Ymap_mul_mem {K K' : Submodule R_66 R_66} {c : ℚ[X]} (hc : c ≠ 0) :
    ∀ w₀ ∈ K, w₀ ∉ K' → Ymap c * w₀ ∈ K' →
      ∃ p : ℚ[X], Irreducible p ∧ ∃ w ∈ K, w ∉ K' ∧ Ymap p * w ∈ K' := by
  induction c using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hc
  | unit u hu =>
    intro w₀ _ hw₀ hmem
    obtain ⟨v, hv⟩ := hu.map Ymap
    refine absurd ?_ hw₀
    have : w₀ = (↑v⁻¹ : R_66) * (Ymap u * w₀) := by
      rw [← hv, ← mul_assoc, Units.inv_mul, one_mul]
    rw [this]; exact K'.smul_mem _ hmem
  | mul a i ha hi ih =>
    intro w₀ hw₀K hw₀ hmem
    rw [map_mul, mul_assoc] at hmem
    by_cases h : Ymap a * w₀ ∈ K'
    · exact ih ha w₀ hw₀K hw₀ h
    · exact ⟨i, hi, Ymap a * w₀, K.smul_mem _ hw₀K, h, hmem⟩

theorem projective_ideal (K : Submodule R_66 R_66) : Module.Projective R_66 K :=
  R_66_isLeftHereditary K

/-- A principal left ideal `S a`, `a ≠ 0`, is free of rank one. -/
theorem nonempty_span_singleton_equiv {a : R_66} (ha : a ≠ 0) :
    Nonempty (Submodule.span R_66 {a} ≃ₗ[R_66] R_66) := by
  have := R_66_isDomain
  exact ⟨(LinearEquiv.toSpanNonzeroSingleton R_66 R_66 a ha).symm⟩

/-- **Stable freeness** (McConnell–Robson 7.11.4(i) with `R = ℚ[y]` a PID): `I ⊕ S ≅ S²`. -/
theorem stablyFree {I : Submodule R_66 R_66} (hI : I ≠ ⊥) :
    Nonempty ((I × R_66) ≃ₗ[R_66] (R_66 × R_66)) := by
  classical
  have hex : ∃ n, ∃ g ∈ I, g ≠ 0 ∧ ord g = n := by
    obtain ⟨g, hg, hg0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    exact ⟨_, g, hg, hg0, rfl⟩
  obtain ⟨f₀, hf₀I, hf₀0, hf₀d⟩ := Nat.find_spec hex
  have hmin : ∀ g ∈ I, g ≠ 0 → ord f₀ ≤ ord g := fun g hg hg0 => by
    rw [hf₀d]; exact Nat.find_min' hex ⟨g, hg, hg0, rfl⟩
  obtain ⟨c₀, hc₀⟩ := exists_symb f₀
  have hc₀0 : c₀ ≠ 0 := by
    rintro rfl
    rw [map_zero] at hc₀
    rcases Nat.eq_zero_or_pos (ord f₀) with h0 | hpos
    · rw [h0, pow_zero, one_apply_eq_self] at hc₀; exact hf₀0 hc₀
    · exact absurd (ord_lt hpos hc₀) (lt_irrefl _)
  have htors := exists_pow_mul_mem_span hf₀I hmin hc₀
  set I₀ := Submodule.span R_66 {f₀}
  have hI₀ : I₀ ≠ ⊥ := by
    rw [Ne, Submodule.span_singleton_eq_bot]; exact hf₀0
  have hI₀I : I₀ ≤ I := (Submodule.span_singleton_le_iff_mem _ _).2 hf₀I
  refine interval_induction hI₀ (P := fun K => K ≤ I → Nonempty ((K × R_66) ≃ₗ[R_66] (R_66 × R_66)))
    ?_ I hI₀I le_rfl
  intro K hK ih hKI
  rcases eq_or_lt_of_le hK with hKeq | hlt
  · subst hKeq
    obtain ⟨e⟩ := nonempty_span_singleton_equiv hf₀0
    exact ⟨e.prodCongr (LinearEquiv.refl _ _)⟩
  obtain ⟨K', hK'1, hK'2, hco⟩ := exists_coatom hlt
  obtain ⟨e'⟩ := ih K' hK'1 hK'2 (hK'2.le.trans hKI)
  obtain ⟨w₀, hw₀K, hw₀⟩ := IsConcreteLE.exists_of_lt hK'2
  obtain ⟨k₀, hk₀⟩ := htors w₀ (hKI hw₀K)
  obtain ⟨p, hp, w, hwK, hw, hpw⟩ := exists_irreducible_of_Ymap_mul_mem (K := K) (K' := K')
    (pow_ne_zero k₀ hc₀0) w₀ hw₀K hw₀ (hK'1 hk₀)
  -- the simple factor `V = K / K'`
  set K'' : Submodule R_66 K := K'.comap K.subtype
  let f' : K →ₗ[R_66] K ⧸ K'' := K''.mkQ
  let f : R_66 →ₗ[R_66] K ⧸ K'' := LinearMap.toSpanSingleton R_66 _ (K''.mkQ ⟨w, hwK⟩)
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨⟨k, hk⟩, rfl⟩ := K''.mkQ_surjective u
    obtain ⟨s, hs⟩ := hco w hwK hw k hk
    refine ⟨s, ?_⟩
    change s • K''.mkQ ⟨w, hwK⟩ = K''.mkQ ⟨k, hk⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change s * w - k ∈ K'
    rw [← neg_sub]; exact neg_mem hs
  have hkerf : LinearMap.ker f = Submodule.span R_66 {Ymap p} := by
    have hker : ∀ s, s ∈ LinearMap.ker f ↔ s * w ∈ K' := by
      intro s
      rw [LinearMap.mem_ker]
      change s • K''.mkQ ⟨w, hwK⟩ = 0 ↔ _
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      rfl
    refine eq_span_of_mem_Ymap_irreducible (I := LinearMap.ker f) (fun htop => hw ?_) hp ?_
    · have : (1 : R_66) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
      simpa using (hker 1).1 this
    · exact (hker _).2 hpw
  have := projective_ideal K
  obtain ⟨sch⟩ := Schanuel.nonempty_equiv f f' hf (Submodule.mkQ_surjective _)
  obtain ⟨eS⟩ := nonempty_span_singleton_equiv (Ymap_ne_zero hp.ne_zero)
  have eK'' : LinearMap.ker f' ≃ₗ[R_66] K' := by
    rw [show LinearMap.ker f' = K'' from Submodule.ker_mkQ K'']
    exact Submodule.comapSubtypeEquivOfLe hK'2.le
  -- `S × K ≃ K' × S`
  have e1 : (R_66 × K) ≃ₗ[R_66] (K' × R_66) :=
    ((LinearEquiv.ofEq _ _ hkerf).trans eS).symm.prodCongr (LinearEquiv.refl _ _) ≪≫ₗ sch ≪≫ₗ
      eK''.prodCongr (LinearEquiv.refl _ _)
  exact ⟨LinearEquiv.prodComm _ _ _ ≪≫ₗ e1 ≪≫ₗ e'⟩

/-! ### Two nonzero left ideals: `I ⊕ J ≅ S²` -/

/-- **The exchange step** (McConnell–Robson 5.7.6): for nonzero left ideals `I ⊆ K`, `J`, there is
a nonzero left ideal `L` with `I ⊕ J ≅ K ⊕ L`. -/
theorem exists_prod_equiv {I J : Submodule R_66 R_66} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    ∀ K, I ≤ K → ∃ L : Submodule R_66 R_66, L ≠ ⊥ ∧ Nonempty ((I × J) ≃ₗ[R_66] (K × L)) := by
  refine interval_induction hI ?_
  intro K hK ih
  rcases eq_or_lt_of_le hK with hKeq | hlt
  · subst hKeq; exact ⟨J, hJ, ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨K', hK'1, hK'2, hco⟩ := exists_coatom hlt
  obtain ⟨L', hL', ⟨e'⟩⟩ := ih K' hK'1 hK'2
  obtain ⟨w, hwK, hw⟩ := IsConcreteLE.exists_of_lt hK'2
  obtain ⟨j, hjL, s, hjs⟩ := exists_mul_mul_not_mem hw hL'
  set K'' : Submodule R_66 K := K'.comap K.subtype
  have hswK : s * w ∈ K := K.smul_mem s hwK
  let f' : K →ₗ[R_66] K ⧸ K'' := K''.mkQ
  let f : L' →ₗ[R_66] K ⧸ K'' :=
    (LinearMap.toSpanSingleton R_66 _ (K''.mkQ ⟨s * w, hswK⟩)).comp L'.subtype
  have hfapply : ∀ l : L', f l = K''.mkQ ⟨l.val * (s * w), K.smul_mem l.val hswK⟩ := by
    intro l
    change l.val • K''.mkQ ⟨s * w, hswK⟩ = _
    rw [← map_smul]; rfl
  have hfeq : ∀ l l' : L', f l = f l' ↔ l.val * (s * w) - l'.val * (s * w) ∈ K' := by
    intro l l'
    rw [hfapply, hfapply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    rfl
  have hjsw : j * (s * w) ∉ K' := by rwa [← mul_assoc]
  have hjswK : j * (s * w) ∈ K := K.smul_mem j hswK
  have hf : Function.Surjective f := by
    intro u
    obtain ⟨⟨k, hk⟩, rfl⟩ := K''.mkQ_surjective u
    obtain ⟨r, hr⟩ := hco _ hjswK hjsw k hk
    refine ⟨⟨r * j, L'.smul_mem r hjL⟩, ?_⟩
    rw [hfapply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    change r * j * (s * w) - k ∈ K'
    rw [← neg_sub, mul_assoc]; exact neg_mem hr
  -- the kernel is nonzero: otherwise `L' ≅ K / K'` would be simple
  have hker : LinearMap.ker f ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective f := LinearMap.ker_eq_bot.1 hbot
    have := R_66_isDomain
    have hj0 : j ≠ 0 := by rintro rfl; simp at hjsw
    have hxjsw : x * j * (s * w) ∉ K' := by
      intro hmem
      have h0 : f ⟨x * j, L'.smul_mem x hjL⟩ = f 0 := by
        rw [hfeq]; simpa using hmem
      have : x * j = 0 := congrArg Subtype.val (hinj h0)
      exact (mul_ne_zero x_ne_zero hj0) this
    obtain ⟨r, hr⟩ := hco _ (K.smul_mem x hjswK)
      (by rw [smul_eq_mul, ← mul_assoc]; exact hxjsw) _ hjswK
    have h1 : f ⟨j, hjL⟩ = f ⟨r * (x * j), L'.smul_mem _ (L'.smul_mem x hjL)⟩ := by
      rw [hfeq]; simpa [mul_assoc, smul_eq_mul] using hr
    have h2 : j = r * (x * j) := congrArg Subtype.val (hinj h1)
    have h3 : (1 - r * x) * j = 0 := by rw [sub_mul, one_mul, mul_assoc, ← h2, sub_self]
    have h4 : r * x = 1 := (sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_right hj0)).symm
    exact not_mul_x_eq_one r h4
  have := projective_ideal K
  have := projective_ideal L'
  obtain ⟨sch⟩ := Schanuel.nonempty_equiv f f' hf (Submodule.mkQ_surjective _)
  have eK'' : LinearMap.ker f' ≃ₗ[R_66] K' := by
    rw [show LinearMap.ker f' = K'' from Submodule.ker_mkQ K'']
    exact Submodule.comapSubtypeEquivOfLe hK'2.le
  set φ : LinearMap.ker f →ₗ[R_66] R_66 := L'.subtype ∘ₗ (LinearMap.ker f).subtype
  have hφ : Function.Injective φ := fun a b h => Subtype.ext (Subtype.ext h)
  refine ⟨LinearMap.range φ, ?_, ⟨?_⟩⟩
  · rw [Ne, LinearMap.range_eq_bot]
    intro h0
    apply hker
    rw [eq_bot_iff]
    intro z hz
    have : φ ⟨z, hz⟩ = φ 0 := by rw [h0]; rfl
    exact (Submodule.mk_eq_zero _ _).1 (hφ this)
  · exact e' ≪≫ₗ (eK''.symm.prodCongr (LinearEquiv.refl _ _)) ≪≫ₗ sch.symm ≪≫ₗ
      LinearEquiv.prodComm _ _ _ ≪≫ₗ
      (LinearEquiv.refl _ _).prodCongr (LinearEquiv.ofInjective φ hφ)

/-- `I ⊕ J ≅ S²` for nonzero left ideals `I`, `J` of `A₁` (McConnell–Robson 7.11.6). -/
theorem prod_equiv_of_ne_bot {I J : Submodule R_66 R_66} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    Nonempty ((I × J) ≃ₗ[R_66] (R_66 × R_66)) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_prod_equiv hI hJ ⊤ le_top
  obtain ⟨eL⟩ := stablyFree hL
  exact ⟨e ≪≫ₗ (Submodule.topEquiv.prodCongr (LinearEquiv.refl _ _)) ≪≫ₗ
    LinearEquiv.prodComm _ _ _ ≪≫ₗ eL⟩

/-! ### Every submodule of `S²` is a quotient of `S²` -/

theorem exists_surjective_of_ideal (K : Submodule R_66 R_66) :
    ∃ g : (R_66 × R_66) →ₗ[R_66] K, Function.Surjective g := by
  by_cases hK : K = ⊥
  · subst hK
    exact ⟨0, fun z => ⟨0, Subsingleton.elim _ _⟩⟩
  · obtain ⟨e⟩ := stablyFree hK
    exact ⟨LinearMap.fst R_66 K R_66 ∘ₗ e.symm.toLinearMap,
      fun z => ⟨e (z, 0), by simp⟩⟩

theorem exists_surjective_of_prod (I J : Submodule R_66 R_66) :
    ∃ g : (R_66 × R_66) →ₗ[R_66] (I × J), Function.Surjective g := by
  by_cases hI : I = ⊥
  · obtain ⟨g, hg⟩ := exists_surjective_of_ideal J
    refine ⟨LinearMap.inr R_66 I J ∘ₗ g, fun z => ?_⟩
    obtain ⟨a, ha⟩ := hg z.2
    refine ⟨a, Prod.ext ?_ ha⟩
    subst hI
    exact Subsingleton.elim _ _
  by_cases hJ : J = ⊥
  · obtain ⟨g, hg⟩ := exists_surjective_of_ideal I
    refine ⟨LinearMap.inl R_66 I J ∘ₗ g, fun z => ?_⟩
    obtain ⟨a, ha⟩ := hg z.1
    refine ⟨a, Prod.ext ha ?_⟩
    subst hJ
    exact Subsingleton.elim _ _
  obtain ⟨e⟩ := prod_equiv_of_ne_bot hI hJ
  exact ⟨e.symm.toLinearMap, e.symm.surjective⟩

/-- Every submodule of `A₁²` is generated by two elements. -/
theorem exists_surjective_of_submodule (N : Submodule R_66 (Fin 2 → R_66)) :
    ∃ g : (R_66 × R_66) →ₗ[R_66] N, Function.Surjective g := by
  set π : N →ₗ[R_66] R_66 := LinearMap.proj 1 ∘ₗ N.subtype
  have := projective_ideal (LinearMap.range π)
  obtain ⟨e₁⟩ := Schanuel.nonempty_equiv_ker_prod π.rangeRestrict π.surjective_rangeRestrict
  set φ : LinearMap.ker π.rangeRestrict →ₗ[R_66] R_66 :=
    LinearMap.proj 0 ∘ₗ N.subtype ∘ₗ (LinearMap.ker π.rangeRestrict).subtype
  have hφ : Function.Injective φ := by
    intro a b hab
    have ha1 : (a.val : Fin 2 → R_66) 1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 a.property)
    have hb1 : (b.val : Fin 2 → R_66) 1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 b.property)
    have h0 : (a.val : Fin 2 → R_66) 0 = (b.val : Fin 2 → R_66) 0 := hab
    refine Subtype.ext (Subtype.ext (funext fun i => ?_))
    fin_cases i
    · exact h0
    · exact ha1.trans hb1.symm
  obtain ⟨g, hg⟩ := exists_surjective_of_prod (LinearMap.range φ) (LinearMap.range π)
  let e : N ≃ₗ[R_66] (LinearMap.range φ × LinearMap.range π) :=
    e₁ ≪≫ₗ (LinearEquiv.ofInjective φ hφ).prodCongr (LinearEquiv.refl _ _)
  exact ⟨e.symm.toLinearMap ∘ₗ g, e.symm.surjective.comp hg⟩

/-! ### `M₂(A₁)` -/

/-- **`M₂(A₁)` is left Bézout.** -/
theorem isBezout_matrix : IsBezout (Matrix (Fin 2) (Fin 2) R_66) := by
  refine (matrix_isBezout_iff 2).2 fun N _ => ?_
  obtain ⟨g, hg⟩ := exists_surjective_of_submodule N
  refine ⟨![(g (1, 0) : Fin 2 → R_66), (g (0, 1) : Fin 2 → R_66)], le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp
  · intro n hn
    obtain ⟨⟨a, b⟩, hab⟩ := hg ⟨n, hn⟩
    have : (⟨n, hn⟩ : N) = a • g (1, 0) + b • g (0, 1) := by
      rw [← hab, ← map_smul, ← map_smul, ← map_add]; simp
    have hn' : n = a • (g (1, 0) : Fin 2 → R_66) + b • (g (0, 1) : Fin 2 → R_66) :=
      congrArg Subtype.val this
    rw [hn']
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-- **`M₂(A₁)` is a principal left ideal ring** (McConnell–Robson 7.11.7). -/
theorem isPrincipalIdealRing_matrix : IsPrincipalIdealRing (Matrix (Fin 2) (Fin 2) R_66) := by
  have := R_66_isNoetherianRing
  have := isBezout_matrix
  infer_instance

/-- **`A₁` is not left Bézout** (Stafford's left ideal `{g | g y ∈ A₁ x}`, McConnell–Robson
7.11.8). -/
theorem not_isBezout : ¬ IsBezout R_66 := by
  intro hB
  have := R_66_isNoetherianRing
  set L : Submodule R_66 R_66 :=
    (Submodule.span R_66 {x}).comap (LinearMap.toSpanSingleton R_66 R_66 y)
  have hmem : ∀ g, g ∈ L ↔ ∃ s, g * y = s * x := by
    intro g
    simp only [L, Submodule.mem_comap, LinearMap.toSpanSingleton_apply, smul_eq_mul,
      Submodule.mem_span_singleton]
    exact ⟨fun ⟨s, hs⟩ => ⟨s, hs.symm⟩, fun ⟨s, hs⟩ => ⟨s, hs.symm⟩⟩
  obtain ⟨g, hg⟩ := hB.isPrincipal_of_FG L (IsNoetherian.noetherian L)
  have hgL : g ∈ L := hg ▸ Submodule.mem_span_singleton_self g
  obtain ⟨z, t, hzt, hne⟩ := stafford_not_principal g ((hmem g).1 hgL)
  have hzL : z ∈ L := (hmem z).2 ⟨t, hzt⟩
  rw [hg, Submodule.mem_span_singleton] at hzL
  obtain ⟨c, hc⟩ := hzL
  exact hne c hc.symm

theorem not_isPrincipalIdealRing : ¬ IsPrincipalIdealRing R_66 := fun _ => not_isBezout inferInstance

end R_66

end DartLean
