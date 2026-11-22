module

public import DartLean.RingProperties.P_64.Def
public import DartLean.Slop.Completion.LinearCompact
public import DartLean.Slop.Completion.LinearCompactExtension
public import DartLean.Slop.Completion.LinearCompactNoetherianHelpers
public import DartLean.Slop.Completion.AlmostMaximalDomain
public import Mathlib.RingTheory.Jacobson.Radical

@[expose] public section

universe u

namespace DartLean

/-! # `T_100879` — left Noetherian ∧ right linearly compact ⟹ left linearly compact

**Proof.**  This project's own argument; no literature source was found (DaRT's publications,
Zelinsky 1953, Müller 1970, Sandomierski 1972 and Xue, *Rings with Morita Duality*, LNM 1523
(1992) §17 were searched).  Let `R` be left Noetherian and right linearly compact, `J = J(R)`.
Then `R ⧸ J` is Artinian (right linearly compact ⟹ semilocal, and semilocal is left-right
symmetric).  Let `𝒦` be the set of two-sided ideals `I` with `R ⧸ I` left linearly compact.

1. *Successor step* (`isLinearlyCompact_jacobson_mul`): `I ∈ 𝒦 ⟹ J I ∈ 𝒦`.  The layer `I ⧸ J I`
   is a finitely generated (left Noetherian) module over the Artinian ring `R ⧸ J`, hence
   Artinian, hence linearly compact, and extensions of linearly compact modules are linearly
   compact (Zelinsky 1953).
2. *Limit step* (`isLinearlyCompact_iInf`): `𝒦` is closed under intersections of nonempty
   downward directed families `(I t)`.
   * `R` is complete for the family (`complete`): a compatible family `p t mod I t` is a
     finitely solvable system of *right* congruences (the `I t` are two-sided), solved by right
     linear compactness.
   * The inverse-limit lemma (Zelinsky 1953, Prop. 4; `LCLimit.exists_solution_of_directed`)
     solves a finitely solvable system of left congruences modulo every `Lᵢ + I t`.
   * Every left ideal `L ⊇ ⋂ I t` is closed: `⋂ₜ (L + I t) = L` (`mem_of_forall_mem_sup`).
     Write `L = R a₁ + ⋯ + R aₘ` (left Noetherian) and apply the inverse-limit lemma on `R^m` to
     `v ↦ ∑ vₗ aₗ`.
3. *Termination*: by Zorn, `𝒦` (which contains `R`) has a minimal member `I₀`.  By step 1,
   `J I₀ ∈ 𝒦` and `J I₀ ⊆ I₀`, so `I₀ = J I₀`; `I₀` is a finitely generated left ideal, so
   Nakayama gives `I₀ = 0`.  Hence `R` is left linearly compact.

Step 3 replaces the transfinite `J`-adic filtration `J^{α+1} = J J^α`, `J^λ = ⋂_{α<λ} J^α`:
the minimal member of `𝒦` is where that filtration stops.
-/

namespace T100879

open MulOpposite LCLimit

variable {R : Type u} [Ring R]

/-- A two-sided ideal read as a right ideal, i.e. a left ideal of `Rᵐᵒᵖ`. -/
def opIdeal (I : Ideal R) [I.IsTwoSided] : Ideal Rᵐᵒᵖ where
  carrier := {x | unop x ∈ I}
  add_mem' {x y} hx hy := by simpa using I.add_mem hx hy
  zero_mem' := by simp
  smul_mem' c x hx := by simpa using I.mul_mem_right (unop c) hx

theorem mem_opIdeal {I : Ideal R} [I.IsTwoSided] {x : Rᵐᵒᵖ} : x ∈ opIdeal I ↔ unop x ∈ I :=
  Iff.rfl

/-- **Right linear compactness makes `R` complete for a directed family of two-sided ideals.** -/
theorem complete (hLC : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ) {T : Type*} [Nonempty T] (I : T → Ideal R)
    [∀ t, (I t).IsTwoSided] (hdir : Directed (· ≥ ·) I) (p : T → R)
    (hp : ∀ s t, I s ≤ I t → p s - p t ∈ I t) : ∃ x, ∀ t, x - p t ∈ I t := by
  obtain ⟨x, hx⟩ := hLC.system (fun t => opIdeal (I t)) (fun t => op (p t)) fun s => by
    obtain ⟨z, hz⟩ := hdir.finset_le s
    exact ⟨op (p z), fun t ht => by
      rw [mem_opIdeal, ← op_sub, unop_op]; exact hp z t (hz t ht)⟩
  exact ⟨unop x, fun t => by simpa [mem_opIdeal] using hx t⟩

/-- `R^m ⧸ I^m` is linearly compact when `R ⧸ I` is. -/
theorem isLinearlyCompact_quotient_pi (I : Ideal R) (h : IsLinearlyCompact R (R ⧸ I)) (m : ℕ) :
    IsLinearlyCompact R ((Fin m → R) ⧸ Submodule.pi Set.univ (fun _ => I)) := by
  let φ : (Fin m → R) →ₗ[R] (Fin m → R ⧸ I) := LinearMap.pi fun l => I.mkQ ∘ₗ LinearMap.proj l
  have hφ : Function.Surjective φ := fun w => by
    choose v hv using fun l => I.mkQ_surjective (w l)
    exact ⟨v, funext fun l => hv l⟩
  have hker : LinearMap.ker φ = Submodule.pi Set.univ (fun _ => I) := by
    ext w
    simp [φ, funext_iff]
  rw [← hker]
  exact (h.funFin m).of_surjective (φ.quotKerEquivOfSurjective hφ).symm.toLinearMap
    (φ.quotKerEquivOfSurjective hφ).symm.surjective

/-- **Closure**: for a directed family `I t` of two-sided ideals with every `R ⧸ I t` left
linearly compact, every left ideal `L ⊇ ⋂ I t` satisfies `⋂ₜ (L + I t) = L`. -/
theorem mem_of_forall_mem_sup [IsNoetherianRing R] (hLC : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ)
    {T : Type*} [Nonempty T] (I : T → Ideal R) [∀ t, (I t).IsTwoSided]
    (hdir : Directed (· ≥ ·) I) (hlc : ∀ t, IsLinearlyCompact R (R ⧸ I t)) (L : Ideal R)
    (hL : ⨅ t, I t ≤ L) (y : R) (hy : ∀ t, y ∈ L ⊔ I t) : y ∈ L := by
  classical
  obtain ⟨m, a, ha⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian L)
  let g : (Fin m → R) →ₗ[R] R :=
    { toFun := fun v => ∑ l, v l * a l
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v => by simp [Finset.mul_sum, mul_assoc] }
  have hg : ∀ v, g v = ∑ l, v l * a l := fun _ => rfl
  have hLg : ∀ z, z ∈ L ↔ ∃ v, g v = z := by
    intro z
    rw [← ha, Submodule.mem_span_range_iff_exists_fun]
    simp [hg]
  have hv : ∀ t, ∃ v, y - g v ∈ I t := by
    intro t
    obtain ⟨l, hl, j, hj, rfl⟩ := Submodule.mem_sup.mp (hy t)
    obtain ⟨v, rfl⟩ := (hLg l).mp hl
    exact ⟨v, by simpa using hj⟩
  choose v hv using hv
  set F' : T → Submodule R (Fin m → R) := fun t => Submodule.pi Set.univ (fun _ => I t)
    with hF'
  have hF'mono : ∀ s t, I s ≤ I t → F' s ≤ F' t := fun s t h w hw l _ =>
    h (hw l (Set.mem_univ l))
  have hdir' : Directed (· ≥ ·) F' := fun s t =>
    let ⟨u, h₁, h₂⟩ := hdir s t; ⟨u, hF'mono u s h₁, hF'mono u t h₂⟩
  have hlc' : ∀ t, IsLinearlyCompact R ((Fin m → R) ⧸ F' t) := fun t =>
    isLinearlyCompact_quotient_pi (I t) (hlc t) m
  have hcomp' : ∀ w : T → Fin m → R, (∀ s t, F' s ≤ F' t → w s - w t ∈ F' t) →
      ∃ x, ∀ t, x - w t ∈ F' t := by
    intro w hw
    have hw' : ∀ s t, I s ≤ I t → ∀ l, w s l - w t l ∈ I t := fun s t h l => by
      simpa using hw s t (hF'mono s t h) l (Set.mem_univ l)
    choose x hx using fun l => complete hLC I hdir (fun t => w t l) fun s t h => hw' s t h l
    exact ⟨x, fun t l _ => by simpa using hx l t⟩
  have hF'le : ∀ t, F' t ≤ Submodule.comap g (I t) := by
    intro t w hw
    rw [Submodule.mem_comap, hg]
    exact Submodule.sum_mem _ fun l _ => Ideal.mul_mem_right _ _ (hw l (Set.mem_univ l))
  have hfin : ∀ s : Finset T, ∃ x, ∀ t ∈ s, x - v t ∈ Submodule.comap g (I t) := by
    intro s
    obtain ⟨z, hz⟩ := hdir.finset_le s
    refine ⟨v z, fun t ht => ?_⟩
    rw [Submodule.mem_comap, map_sub]
    have : g (v z) - g (v t) = (y - g (v t)) - (y - g (v z)) := by abel
    rw [this]
    exact sub_mem (hv t) (hz t ht (hv z))
  obtain ⟨r, hr⟩ := exists_solution_of_directed F' hdir' hlc' hcomp'
    (fun t => Submodule.comap g (I t)) v hfin
  have hyr : y - g r ∈ ⨅ t, I t := by
    refine (Submodule.mem_iInf _).mpr fun t => ?_
    have h1 : r - v t ∈ Submodule.comap g (I t) := by
      simpa [sup_eq_left.mpr (hF'le t)] using hr t t
    rw [Submodule.mem_comap, map_sub] at h1
    have : y - g r = (y - g (v t)) - (g r - g (v t)) := by abel
    rw [this]
    exact sub_mem (hv t) h1
  have : y = (y - g r) + g r := by abel
  rw [this]
  exact add_mem (hL hyr) ((hLg _).mpr ⟨r, rfl⟩)

/-- **Limit step**: the intersection of a nonempty directed family of two-sided ideals `I t` with
every `R ⧸ I t` left linearly compact again has a left linearly compact quotient. -/
theorem isLinearlyCompact_iInf [IsNoetherianRing R] (hLC : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ)
    {T : Type*} [Nonempty T] (I : T → Ideal R) [∀ t, (I t).IsTwoSided]
    (hdir : Directed (· ≥ ·) I) (hlc : ∀ t, IsLinearlyCompact R (R ⧸ I t)) :
    IsLinearlyCompact R (R ⧸ ⨅ t, I t) := by
  set K : Ideal R := ⨅ t, I t with hK
  intro ι N c hfin
  choose c' hc' using fun i => K.mkQ_surjective (c i)
  set N' : ι → Ideal R := fun i => Submodule.comap K.mkQ (N i) with hN'
  have hfin' : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, x - c' i ∈ N' i := by
    intro s
    obtain ⟨xb, hxb⟩ := hfin s
    obtain ⟨x, rfl⟩ := K.mkQ_surjective xb
    exact ⟨x, fun i hi => by simpa [hN', map_sub, hc' i] using hxb i hi⟩
  obtain ⟨x, hx⟩ := exists_solution_of_directed (M := R) I hdir hlc
    (complete hLC I hdir) N' c' hfin'
  have hKN : ∀ i, K ≤ N' i := fun i z hz => by
    simp only [hN', Submodule.mem_comap]
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero K).mpr hz]
    exact (N i).zero_mem
  refine ⟨K.mkQ x, fun i => ?_⟩
  have := mem_of_forall_mem_sup hLC I hdir hlc (N' i) (hKN i) _ fun t => hx t i
  simpa [hN', map_sub, hc' i] using this

/-- **Successor step**: `R ⧸ I` left linearly compact ⟹ `R ⧸ J I` left linearly compact, for a
two-sided `I` in a left Noetherian ring with `R ⧸ J` Artinian. -/
theorem isLinearlyCompact_jacobson_mul [IsNoetherianRing R]
    [IsArtinianRing (R ⧸ Ring.jacobson R)] (I : Ideal R) [I.IsTwoSided]
    (h : IsLinearlyCompact R (R ⧸ I)) : IsLinearlyCompact R (R ⧸ Ring.jacobson R * I) := by
  set J := Ring.jacobson R
  have hle : J * I ≤ I := Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs
  set P : Submodule R (R ⧸ J * I) := Submodule.map (J * I).mkQ I with hP
  refine IsLinearlyCompact.of_submodule_quotient (N := P) ?_ ?_
  · have : IsArtinian R P := by
      apply isArtinian_of_smul_eq_zero J
      rintro a ha ⟨_, hx⟩
      obtain ⟨r, hr, rfl⟩ := Submodule.mem_map.mp hx
      apply Subtype.ext
      change a • (J * I).mkQ r = 0
      rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, smul_eq_mul]
      exact Ideal.mul_mem_mul ha hr
    exact isLinearlyCompact_of_isArtinian
  · exact h.of_surjective (Submodule.quotientQuotientEquivQuotient _ _ hle).symm.toLinearMap
      (Submodule.quotientQuotientEquivQuotient _ _ hle).symm.surjective

/-- **Left Noetherian ∧ right linearly compact ⟹ left linearly compact.** -/
theorem isLinearlyCompact_of_op [IsNoetherianRing R] (hLC : IsLinearlyCompact Rᵐᵒᵖ Rᵐᵒᵖ) :
    IsLinearlyCompact R R := by
  have : IsArtinianRing (R ⧸ Ring.jacobson R) :=
    (SymmetricRingProperty.symmetric_iff R P_24).mpr (p24_of_isLinearlyCompact hLC)
  set K : Set (Ideal R) := {I | I.IsTwoSided ∧ IsLinearlyCompact R (R ⧸ I)} with hKdef
  have htop : (⊤ : Ideal R) ∈ K := ⟨inferInstance, IsLinearlyCompact.of_subsingleton⟩
  obtain ⟨I₀, -, hI₀⟩ := zorn_le_nonempty₀ (α := (Ideal R)ᵒᵈ) K (fun C hCK hC y hy => by
    have : Nonempty C := ⟨⟨y, hy⟩⟩
    have : ∀ t : C, (OrderDual.ofDual (t : (Ideal R)ᵒᵈ)).IsTwoSided := fun t => (hCK t.property).1
    have hdir : Directed (· ≥ ·) fun t : C => OrderDual.ofDual (t : (Ideal R)ᵒᵈ) := by
      intro S S'
      rcases hC.total S.property S'.property with h | h
      · exact ⟨S', h, le_rfl⟩
      · exact ⟨S, le_rfl, h⟩
    refine ⟨OrderDual.toDual (⨅ t : C, OrderDual.ofDual (t : (Ideal R)ᵒᵈ)),
      ⟨(inferInstance : (⨅ t : C, OrderDual.ofDual (t : (Ideal R)ᵒᵈ)).IsTwoSided),
        isLinearlyCompact_iInf hLC _ hdir fun t => (hCK t.property).2⟩, fun z hz => ?_⟩
    exact iInf_le (fun t : C => OrderDual.ofDual (t : (Ideal R)ᵒᵈ)) ⟨z, hz⟩)
    (OrderDual.toDual ⊤) htop
  change Ideal R at I₀
  obtain ⟨_, hI₀lc⟩ : I₀ ∈ K := hI₀.prop
  have hJI : Ring.jacobson R * I₀ ∈ K :=
    ⟨inferInstance, isLinearlyCompact_jacobson_mul I₀ hI₀lc⟩
  have hle : Ring.jacobson R * I₀ ≤ I₀ :=
    Ideal.mul_le.mpr fun r _ s hs => Ideal.mul_mem_left _ r hs
  have hge : I₀ ≤ Ring.jacobson R • I₀ :=
    @Maximal.le_of_ge _ _ _ (OrderDual.toDual I₀) (OrderDual.toDual (Ring.jacobson R * I₀))
      hI₀ hJI hle
  have hbot : I₀ = ⊥ := (IsNoetherian.noetherian I₀).eq_bot_of_le_jacobson_smul hge
  subst hbot
  exact hI₀lc.of_surjective (Submodule.quotEquivOfEqBot ⊥ rfl).toLinearMap
    (Submodule.quotEquivOfEqBot ⊥ rfl).surjective

end T100879

variable {R : Type u} [Ring R]

/-- **T_100879, mirrored** (side codes `3 ∧ 2 ⟹ 3`): *right Noetherian ∧ left linearly compact ⟹
right linearly compact*. -/
theorem T_100879_right : P_64.right R ∧ P_170.left R → P_170.right R :=
  fun ⟨h1, h2⟩ =>
    haveI : IsNoetherianRing Rᵐᵒᵖ := h1
    T100879.isLinearlyCompact_of_op (R := Rᵐᵒᵖ) (P_170.well_defined (RingEquiv.opOp R) h2)

/-- **T_100879** (matching `T_100879/LOG.yaml`, side codes `2 ∧ 3 ⟹ 2`). -/
@[dart_ring_theorem]
theorem T_100879 : P_64.left R ∧ P_170.right R → P_170.left R :=
  fun ⟨h1, h2⟩ =>
    haveI : IsNoetherianRing R := h1
    T100879.isLinearlyCompact_of_op h2

end DartLean
