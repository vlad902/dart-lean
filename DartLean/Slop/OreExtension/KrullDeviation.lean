module

public import DartLean.Slop.Dimension.KrullDeviation
public import DartLean.Slop.OreExtension.WeylDivisionRing

@[expose] public section

/-! # Krull deviation of differential polynomial rings -/

namespace DartLean

universe u

namespace DiffPoly

variable {k : Type u} [Ring k] {d : RingDerivation k}

/-- Proper inclusion of left ideals is detected by the sequence of coefficient ideals. -/
theorem strictMono_lcIdeal :
    StrictMono (fun I : Ideal (DiffPoly d) => (⟨lcIdeal I, lcIdeal_mono I⟩ : ℕ →o Ideal k)) := by
  intro I J hIJ
  have hle : ∀ n, lcIdeal I n ≤ lcIdeal J n := fun n _ ⟨f, hf, hfd, hfc⟩ =>
    ⟨f, hIJ.le hf, hfd, hfc⟩
  apply lt_of_le_not_ge hle
  intro hJI
  have hmem : ∀ n, ∀ f ∈ J, DegLe d f n → f ∈ I := by
    intro n
    induction n with
    | zero =>
      intro f hf hfd
      obtain ⟨g, hg, hgd, hgf⟩ := hJI 0 ⟨f, hf, hfd, rfl⟩
      have heq : g = f := eq_of_degLe_of_coeff hgd hfd fun i => by
        have hi : (i : ℕ) = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ i.isLt)
        simpa only [hi] using hgf
      exact heq ▸ hg
    | succ n ih =>
      intro f hf hfd
      obtain ⟨g, hg, hgd, hgf⟩ := hJI (n + 1) ⟨f, hf, hfd, rfl⟩
      have hsub : DegLe d (f - g) n := by
        intro j hj
        rcases eq_or_ne j (n + 1) with rfl | hne
        · change coeff d (f - g) (n + 1) = 0
          rw [coeff_sub_eq, hgf, sub_self]
        · exact degLe_sub hfd hgd j (by omega)
      have hd := ih (f - g) (J.sub_mem hf (hIJ.le hg)) hsub
      simpa only [sub_add_cancel] using I.add_mem hd hg
  apply hIJ.not_ge
  intro f hf
  by_cases h0 : f = 0
  · exact h0 ▸ I.zero_mem
  · obtain ⟨n, hn, _⟩ := exists_degLe_coeff_ne_zero h0
    exact hmem n f hf hn

/-- Adjoining a differential polynomial variable raises the deviation of the
left-ideal lattice by at most one. -/
theorem krullDev_le [IsNoetherianRing k] {α : Ordinal.{u}}
    (h : KrullDev.KLE α (⊥ : Ideal k) ⊤) :
    KrullDev.KLE (α + 1) (⊥ : Ideal (DiffPoly d)) ⊤ :=
  KrullDev.KLE.of_strictMono _ strictMono_lcIdeal
    (h.monotoneSequences.sub (fun _ => bot_le) (fun _ => le_top))

end DiffPoly

end DartLean
