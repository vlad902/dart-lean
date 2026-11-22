module

public import DartLean.Slop.RingProperties.P_14.Def
public import DartLean.Slop.Rings.R_189.Basis
public import DartLean.Slop.Rings.R_189.CohnPathRegular

@[expose] public section

namespace DartLean

/-! # `RING_000189` is von Neumann regular (`PROP_000014`)

DART records `PROP_000014` as **true**, citing Abrams–Bell–Rangaswamy, *On prime nonprimitive von
Neumann regular algebras*, Trans. Amer. Math. Soc. **366** (2014), Theorem 6.8, which invokes
[Abrams–Rangaswamy, *Regularity conditions for arbitrary Leavitt path algebras*, Algebr.
Represent. Theory **13** (2010) 319–334, Theorem 1]: `L_K(E)` is von Neumann regular iff `E` is
acyclic, together with their Lemma 6.7(3) (regularity passes to the unitization).

The proof here is the general theorem `CohnPath.isVonNeumannRegular_of_finitePaths` of
`DartLean.Slop.Rings.R_189.CohnPathRegular` — a Cohn path algebra is von Neumann regular as soon as every
finite set of vertices sits inside a finite, predecessor-closed set of vertices receiving only
finitely many paths — applied to `E_{F(ℝ)}`.  The hypothesis holds for this graph for a reason
special to it: the predecessors of a vertex `A ∈ F(ℝ)` are exactly the nonempty subsets of `A`,
so the vertices `v` with `v ⊆ A₀` form such a set for every finite `A₀ ⊆ ℝ`, and a path into it
is a strictly increasing chain of subsets of `A₀`, hence of length at most `|A₀|`.

(Since every vertex of `E_{F(ℝ)}` is an infinite emitter, `(CK2)` is vacuous and the Leavitt path
algebra's unitization `R_189` *is* the unital Cohn path algebra — see `Def.lean` — so the
acyclicity argument applies to it directly, with no separate unitization step.)
-/

namespace R_189

open CohnPath

/-! ### `E_{F(ℝ)}` is acyclic, in the strong form needed -/

/-- Each edge strictly enlarges its vertex. -/
theorem src_ssubset_rng (e : Edge189) : ((src189 e).val : Finset ℝ) ⊂ (rng189 e).val := e.property

/-- Along a path the vertex only grows: this is acyclicity of `E_{F(ℝ)}`. -/
theorem subset_endp {u : Vert189} {m : List Edge189} (hm : IsPath src189 rng189 u m) :
    ((u.val : Finset ℝ)) ⊆ ((endp rng189 u m).val : Finset ℝ) := by
  induction m generalizing u with
  | nil => simp
  | cons e m ih =>
      obtain ⟨rfl, hm⟩ := hm
      exact (src_ssubset_rng e).subset.trans (ih hm)

/-- A path of length `n` into `A` forces `|A|` to exceed the source by at least `n`: each edge
adds at least one element. -/
theorem length_add_card_le {u : Vert189} {m : List Edge189} (hm : IsPath src189 rng189 u m) :
    m.length + ((u.val : Finset ℝ)).card ≤ (((endp rng189 u m).val : Finset ℝ)).card := by
  induction m generalizing u with
  | nil => simp
  | cons e m ih =>
      obtain ⟨rfl, hm⟩ := hm
      have h1 : ((src189 e).val : Finset ℝ).card < ((rng189 e).val : Finset ℝ).card :=
        Finset.card_lt_card (src_ssubset_rng e)
      have h2 := ih hm
      simp only [List.length_cons, endp_cons]
      omega

/-! ### The finite predecessor-closed pieces -/

/-- The vertices of `E_{F(ℝ)}` contained in a fixed finite subset `A₀` of `ℝ`.  This is the
predecessor-closure of `A₀` (when `A₀` is nonempty), and it is finite. -/
def VH (A₀ : Finset ℝ) : Set Vert189 := {v : Vert189 | (v.val : Finset ℝ) ⊆ A₀}

theorem finite_VH (A₀ : Finset ℝ) : (VH A₀).Finite := by
  have h1 : {s : Finset ℝ | s ⊆ A₀}.Finite :=
    Set.Finite.ofFinset A₀.powerset (fun s => by simp)
  have h2 : VH A₀ = (fun v : Vert189 => (v.val : Finset ℝ)) ⁻¹' {s : Finset ℝ | s ⊆ A₀} := rfl
  rw [h2]
  exact h1.preimage (fun a _ b _ hab => Subtype.ext hab)

/-- `VH A₀` is closed under predecessors. -/
theorem VH_pred (A₀ : Finset ℝ) (w : Vert189) (k : List Edge189)
    (hk : IsPath src189 rng189 w k) (h : endp rng189 w k ∈ VH A₀) : w ∈ VH A₀ :=
  (subset_endp hk).trans h

theorem finite_edges_into (A₀ : Finset ℝ) : {e : Edge189 | rng189 e ∈ VH A₀}.Finite := by
  have h2 : {e : Edge189 | rng189 e ∈ VH A₀}
      = (fun e : Edge189 => (e.val : Vert189 × Vert189)) ⁻¹' ((VH A₀) ×ˢ (VH A₀)) := by
    ext e
    exact ⟨fun he => ⟨(src_ssubset_rng e).subset.trans he, he⟩, fun he => he.2⟩
  rw [h2]
  exact ((finite_VH A₀).prod (finite_VH A₀)).preimage (fun a _ b _ hab => Subtype.ext hab)

/-- Only finitely many paths end inside `VH A₀`. -/
theorem finite_pathsInto_VH (A₀ : Finset ℝ) :
    {x : Vert189 × List Edge189 |
      IsPath src189 rng189 x.1 x.2 ∧ endp rng189 x.1 x.2 ∈ VH A₀}.Finite := by
  refine finite_pathsInto (finite_VH A₀) (finite_edges_into A₀) (VH_pred A₀) A₀.card ?_
  intro w k hk hmem
  have h1 := length_add_card_le hk
  have h2 : (((endp rng189 w k).val : Finset ℝ)).card ≤ A₀.card := Finset.card_le_card hmem
  omega

/-! ### The theorem -/

/-- **`RING_000189` is von Neumann regular** (`PROP_000014`, `has_on_left = true`).

Every element of `R_189` lies in a finite-dimensional semisimple subalgebra
`ℚ·1 + span_ℚ {p q* : r(p) = r(q) ⊆ A₀}` of `R_189` (`A₀` a finite subset of `ℝ` large enough to
carry the finitely many monomials occurring in the element), and regularity of an element is
inherited from any unital subring containing it. -/
@[dart_ring_property]
theorem P_14_R_189 : P_14 R_189 := by
  change IsVonNeumannRegular R_189
  refine CohnPath.isVonNeumannRegular_of_finitePaths S189 rep189 rep189_pv rep189_pe rep189_ps
    adjoin_gens_eq_top ?_
  intro F
  refine ⟨VH (F.sup (fun v : Vert189 => (v.val : Finset ℝ))), ?_, finite_VH _, VH_pred _,
    finite_pathsInto_VH _⟩
  intro v hv
  exact Finset.le_sup (f := fun v : Vert189 => (v.val : Finset ℝ)) (Finset.mem_coe.1 hv)

end R_189

end DartLean
