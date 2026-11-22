module

public import DartLean.Slop.RingProperties.P_7.Def
public import DartLean.Slop.RingProperties.P_39.Def
public import DartLean.RingProperties.P_70.Def
public import DartLean.Slop.Injectivity.HereditaryInjective

@[expose] public section

universe u

namespace DartLean

/-! # Osofsky's lemma: a left hereditary Baer ring is orthogonally finite

**Osofsky's lemma** (B. L. Osofsky, *Rings all of whose finitely generated modules are
injective*, Pacific J. Math. **14** (1964) 645–650; stated as Lemma 10.3 of N. V. Dung,
D. V. Huynh, P. F. Smith and R. Wisbauer, *Extending Modules*, Pitman Research Notes in Math.
**313** (1994)).  Let `e₀, e₁, …` be orthogonal nonzero idempotents of `R` and suppose that for
every `A ⊆ ℕ` there is `f_A ∈ R` with `eᵢ f_A = eᵢ` (`i ∈ A`) and `f_A eⱼ = 0` (`j ∉ A`).  Let
`L = {r | r eᵢ = 0 for almost all i}`.  Then for any module `M ⊇ R`, `M / L` is not injective.

Over a left hereditary ring every quotient of an injective module is injective
(`injective_quotient_of_forall_projective_ideal`), and a Baer ring supplies the `f_A`
(`l({eⱼ}_{j ∉ A}) = R f_A`).  Hence (`P_39_of_P_70_left_of_P_7`): **a left hereditary Baer ring
is orthogonally finite.**

The book's proof extends `{A_n}` (a partition of `ℕ` into infinite blocks) to a *maximal*
almost-disjoint family by Zorn's lemma.  This is not needed: it suffices to let the second family
be *all* `D` meeting every block finitely (`V` below); the choice set used at the end of the
proof is itself such a `D`.

Main declarations:
* `OsofskyHered.almostAnn` — the left ideal `L`;
* `OsofskyHered.false_of_injective_quotient` — Osofsky's lemma;
* `OsofskyHered.P_39_of_P_70_left_of_P_7` — left hereditary + Baer ⟹ orthogonally finite.
-/

namespace OsofskyHered

variable {R : Type u} [Ring R]

/-- `L(e) = {r | r eᵢ = 0 for almost all i}`, a left ideal. -/
def almostAnn (e : ℕ → R) : Ideal R where
  carrier := {r | {i | r * e i ≠ 0}.Finite}
  add_mem' {a b} ha hb := (ha.union hb).subset fun i hi => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hi (by rw [add_mul, h.1, h.2, add_zero])
  zero_mem' := by simp
  smul_mem' c x hx := hx.subset fun i hi h => hi (by rw [smul_eq_mul, mul_assoc, h, mul_zero])

theorem mem_almostAnn {e : ℕ → R} {r : R} : r ∈ almostAnn e ↔ {i | r * e i ≠ 0}.Finite :=
  Iff.rfl

/-- The `n`-th block `{m | (unpair m).1 = n}` of a partition of `ℕ` into infinite sets. -/
def block (n : ℕ) : Set ℕ := {m | (Nat.unpair m).1 = n}

theorem block_infinite (n : ℕ) : (block n).Infinite :=
  Set.infinite_of_injective_forall_mem (f := fun k => Nat.pair n k)
    (fun a b h => by simpa using congrArg (fun m => (Nat.unpair m).2) h)
    (fun k => by simp [block])

theorem eq_of_mem_block {m n k : ℕ} (hn : m ∈ block n) (hk : m ∈ block k) : n = k :=
  hn.symm.trans hk

/-- An element of `span {f A | A ∈ S}` is killed on the right by every `eᵢ` with `i` outside
finitely many members of `S`. -/
theorem exists_finset_of_mem_span {e : ℕ → R} {f : Set ℕ → R}
    (hf : ∀ A j, j ∉ A → f A * e j = 0) {S : Set (Set ℕ)} {y : R}
    (hy : y ∈ Submodule.span R (f '' S)) :
    ∃ F : Finset (Set ℕ), (↑F : Set (Set ℕ)) ⊆ S ∧ ∀ i, (∀ A ∈ F, i ∉ A) → y * e i = 0 := by
  classical
  induction hy using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    exact ⟨{A}, by simpa using hA, fun i hi => hf A i (hi A (Finset.mem_singleton_self A))⟩
  | zero => exact ⟨∅, by simp, fun i _ => zero_mul _⟩
  | add x y _ _ hx hy =>
    obtain ⟨F, hFS, hF⟩ := hx
    obtain ⟨G, hGS, hG⟩ := hy
    refine ⟨F ∪ G, by simp [Set.union_subset_iff, hFS, hGS], fun i hi => ?_⟩
    rw [add_mul, hF i (fun A hA => hi A (Finset.mem_union_left _ hA)),
      hG i (fun A hA => hi A (Finset.mem_union_right _ hA)), add_zero]
  | smul a x _ hx =>
    obtain ⟨F, hFS, hF⟩ := hx
    exact ⟨F, hFS, fun i hi => by rw [smul_eq_mul, mul_assoc, hF i hi, mul_zero]⟩

/-- **Osofsky's lemma** (DHSW, *Extending Modules*, Lemma 10.3).  With orthogonal nonzero
idempotents `eᵢ` and elements `f_A` (`eᵢ f_A = eᵢ` for `i ∈ A`, `f_A eⱼ = 0` for `j ∉ A`), no
module `M ⊇ R` has `M / L` injective, `L = almostAnn e`. -/
theorem false_of_injective_quotient (e : ℕ → R) (he : OrthogonalIdempotents e)
    (hne : ∀ n, e n ≠ 0) (f : Set ℕ → R) (hf₁ : ∀ A i, i ∈ A → e i * f A = e i)
    (hf₂ : ∀ A j, j ∉ A → f A * e j = 0) {M : Type u} [AddCommGroup M] [Module R M]
    (ι : R →ₗ[R] M) (hι : Function.Injective ι)
    (hinj : Module.Injective R (M ⧸ Submodule.map ι (almostAnn e))) : False := by
  classical
  set L := almostAnn e with hL
  set L' : Submodule R M := Submodule.map ι L with hL'
  let U : Set (Set ℕ) := Set.range block
  let V : Set (Set ℕ) := {D | ∀ n, (block n ∩ D).Finite}
  let P : Submodule R (R ⧸ L) := (Submodule.span R (f '' U)).map L.mkQ
  let Q : Submodule R (R ⧸ L) := (Submodule.span R (f '' V)).map L.mkQ
  -- the `U`-part and the `V`-part of `R / L` are independent
  have hdisj : Disjoint P Q := by
    rw [Submodule.disjoint_def]
    rintro x ⟨y, hy, rfl⟩ ⟨z, hz, hzy⟩
    obtain ⟨F, hFU, hF⟩ := exists_finset_of_mem_span hf₂ hy
    obtain ⟨G, hGV, hG⟩ := exists_finset_of_mem_span hf₂ hz
    have hyz : z - y ∈ L := (Submodule.Quotient.eq L).mp hzy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change {i | y * e i ≠ 0}.Finite
    refine Set.Finite.subset (s := ⋃ A ∈ (F : Set (Set ℕ)),
        ({i | (z - y) * e i ≠ 0} ∪ ⋃ D ∈ (G : Set (Set ℕ)), A ∩ D))
      (F.finite_toSet.biUnion fun A hA =>
        (show {i | (z - y) * e i ≠ 0}.Finite from hyz).union
          (G.finite_toSet.biUnion fun D hD => ?_)) ?_
    · obtain ⟨n, rfl⟩ := hFU hA
      exact (hGV hD) n
    · intro i hi
      have hex : ∃ A ∈ F, i ∈ A := by
        by_contra hcon
        push Not at hcon
        exact hi (hF i hcon)
      obtain ⟨A, hAF, hiA⟩ := hex
      refine Set.mem_iUnion₂.mpr ⟨A, hAF, ?_⟩
      by_cases h0 : (z - y) * e i = 0
      · right
        have hz0 : z * e i ≠ 0 := by
          rw [sub_mul, sub_eq_zero] at h0
          rw [h0]
          exact hi
        have hexD : ∃ D ∈ G, i ∈ D := by
          by_contra hcon
          push Not at hcon
          exact hz0 (hG i hcon)
        obtain ⟨D, hDG, hiD⟩ := hexD
        exact Set.mem_iUnion₂.mpr ⟨D, hDG, hiA, hiD⟩
      · exact Or.inl h0
  -- the partial map: identity on `P`, zero on `Q`
  let φP : (R ⧸ L) →ₗ.[R] (R ⧸ L) := ⟨P, P.subtype⟩
  let φQ : (R ⧸ L) →ₗ.[R] (R ⧸ L) := ⟨Q, 0⟩
  have hH : ∀ (x : φP.domain) (y : φQ.domain), (x : R ⧸ L) = y → φP x = φQ y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    have hxy' : x = y := hxy
    subst hxy'
    have h0 : x = 0 := (Submodule.disjoint_def.mp hdisj) x hx hy
    subst h0
    rfl
  let φ := φP.sup φQ hH
  let θ : (R ⧸ L) →ₗ[R] (M ⧸ L') := L.mapQ L' ι (Submodule.le_comap_map ι L)
  let J : Ideal R := φ.domain.comap L.mkQ
  let g : J →ₗ[R] M ⧸ L' :=
    θ ∘ₗ φ.toFun ∘ₗ (L.mkQ.domRestrict J).codRestrict φ.domain (fun x => x.property)
  obtain ⟨g', hg'⟩ := Module.Baer.of_injective hinj J g
  obtain ⟨m, hm⟩ := Submodule.Quotient.mk_surjective L' (g' 1)
  have hsmul : ∀ x (hx : x ∈ J), Submodule.Quotient.mk (x • m) = g ⟨x, hx⟩ := by
    intro x hx
    rw [Submodule.Quotient.mk_smul, hm, ← map_smul, smul_eq_mul, mul_one, hg' x hx]
  -- `f_A m ≡ f_A` for the blocks `A`
  have hU : ∀ n, ∃ u ∈ L, ι u = f (block n) • m - ι (f (block n)) := by
    intro n
    have hP : L.mkQ (f (block n)) ∈ P :=
      Submodule.mem_map_of_mem (Submodule.subset_span ⟨block n, ⟨n, rfl⟩, rfl⟩)
    have hJ : f (block n) ∈ J := show L.mkQ (f (block n)) ∈ P ⊔ Q from
      Submodule.mem_sup_left hP
    have hg : g ⟨f (block n), hJ⟩ = Submodule.Quotient.mk (ι (f (block n))) := by
      have hφ : φ ⟨L.mkQ (f (block n)), hJ⟩ = L.mkQ (f (block n)) :=
        (LinearPMap.sup_apply hH ⟨L.mkQ (f (block n)), hP⟩ 0 ⟨_, hJ⟩ (by simp)).trans
          (by simp [φP, φQ])
      change θ (φ ⟨L.mkQ (f (block n)), hJ⟩) = _
      rw [hφ]
      rfl
    have := hsmul _ hJ
    rw [hg, Submodule.Quotient.eq] at this
    obtain ⟨u, hu, hu'⟩ := Submodule.mem_map.mp this
    exact ⟨u, hu, hu'⟩
  -- `f_D m ≡ 0` for the sets `D` meeting every block finitely
  have hV : ∀ D ∈ V, ∃ w ∈ L, ι w = f D • m := by
    intro D hD
    have hQ : L.mkQ (f D) ∈ Q := Submodule.mem_map_of_mem (Submodule.subset_span ⟨D, hD, rfl⟩)
    have hJ : f D ∈ J := show L.mkQ (f D) ∈ P ⊔ Q from Submodule.mem_sup_right hQ
    have hg : g ⟨f D, hJ⟩ = 0 := by
      have hφ : φ ⟨L.mkQ (f D), hJ⟩ = 0 :=
        (LinearPMap.sup_apply hH 0 ⟨L.mkQ (f D), hQ⟩ ⟨_, hJ⟩ (by simp)).trans
          (by simp [φP, φQ])
      change θ (φ ⟨L.mkQ (f D), hJ⟩) = _
      rw [hφ, map_zero]
    have := hsmul _ hJ
    rw [hg, Submodule.Quotient.mk_eq_zero] at this
    obtain ⟨w, hw, hw'⟩ := Submodule.mem_map.mp this
    exact ⟨w, hw, hw'⟩
  choose u hu hu' using hU
  -- a choice set `C = {c n}` with `c n ∈ block n` and `u n · e (c n) = 0`
  have hc : ∀ n, ∃ a ∈ block n, a ∉ {i | u n * e i ≠ 0} := fun n =>
    (block_infinite n).exists_notMem_finite (hu n)
  choose c hcb hcu using hc
  have hcu' : ∀ n, u n * e (c n) = 0 := fun n => by simpa using hcu n
  have hcinj : Function.Injective c := fun a b h =>
    eq_of_mem_block (hcb a) (h ▸ hcb b)
  have hCV : Set.range c ∈ V := by
    intro n
    refine (Set.finite_singleton (c n)).subset ?_
    rintro _ ⟨hb, k, rfl⟩
    rw [eq_of_mem_block hb (hcb k)]
    rfl
  obtain ⟨w, hw, hw'⟩ := hV _ hCV
  obtain ⟨d, ⟨n, rfl⟩, hdw⟩ :=
    (Set.infinite_range_of_injective hcinj).exists_notMem_finite hw
  have hdw' : w * e (c n) = 0 := by simpa using hdw
  -- compare the two expressions for `e_d • m`
  have h1 : e (c n) • m = ι (e (c n) * u n + e (c n)) := by
    calc e (c n) • m = (e (c n) * f (block n)) • m := by rw [hf₁ _ _ (hcb n)]
      _ = e (c n) • ι (u n + f (block n)) := by rw [mul_smul, map_add, hu' n, sub_add_cancel]
      _ = ι (e (c n) * u n + e (c n)) := by
        rw [← map_smul, smul_eq_mul, mul_add, hf₁ _ _ (hcb n)]
  have h2 : e (c n) • m = ι (e (c n) * w) := by
    rw [← smul_eq_mul, map_smul, hw', smul_smul, hf₁ _ _ (Set.mem_range_self n)]
  have h3 := congrArg (· * e (c n)) (hι (h1.symm.trans h2))
  simp only [add_mul, mul_assoc, hcu' n, hdw', mul_zero, zero_add, (he.idem (c n)).eq] at h3
  exact hne (c n) h3


/-- **A left hereditary Baer ring is orthogonally finite** (Osofsky's lemma applied to an
injective module containing `R`; the Baer property supplies `f_A` with `R f_A = l({eⱼ}_{j ∉ A})`). -/
theorem P_39_of_P_70_left_of_P_7 (hher : P_70.left R) (h7 : P_7 R) : P_39 R := by
  rintro ⟨e, he, hne⟩
  replace hher : ∀ I : Ideal R, Module.Projective R I := hher
  have key : ∀ A : Set ℕ, ∃ f : R, (∀ i, i ∈ A → e i * f = e i) ∧ ∀ j, j ∉ A → f * e j = 0 := by
    intro A
    obtain ⟨f, hf, hL⟩ := (P7.isCompl_iff_eq_span _).mp (h7 (e '' Aᶜ))
    have hfL : f ∈ leftAnnihilator (e '' Aᶜ) := by rw [hL]; exact Ideal.mem_span_singleton_self f
    refine ⟨f, fun i hi => ?_, fun j hj => hfL _ ⟨j, hj, rfl⟩⟩
    have hiL : e i ∈ leftAnnihilator (e '' Aᶜ) := by
      rintro _ ⟨j, hj, rfl⟩
      exact he.ortho fun hij => hj (hij ▸ hi)
    rw [hL, Ideal.mem_span_singleton'] at hiL
    obtain ⟨a, ha⟩ := hiL
    rw [← ha, mul_assoc, hf.eq]
  choose f hf₁ hf₂ using key
  obtain ⟨M, _, _, ι, hι, hM⟩ := exists_injective_embedding (R := R) R
  exact false_of_injective_quotient e he hne f hf₁ hf₂ ι hι
    (injective_quotient_of_forall_projective_ideal hher hM _)

end OsofskyHered

end DartLean
