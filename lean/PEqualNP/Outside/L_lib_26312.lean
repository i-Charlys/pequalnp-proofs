import Mathlib.Data.Nat.Notation

theorem PEqualNP.Outside.L_lib_26312 : (
  ∀ (E : List (ℕ × ℕ)),
    E = [(0, 4), (0, 6), (0, 7), (1, 3), (1, 4), (1, 8), (2, 3), (2, 4), (2, 5), (2, 7), (3, 4), (3, 5), (3, 6), (4, 8), (5, 6), (6, 9), (7, 9), (8, 9)] →
    ¬ ∃ col : ℕ → Fin 3, ∀ e ∈ E, col e.1 ≠ col e.2
  ) := by
  intro E hE ⟨col, hcol⟩
  subst hE
  have h04 : (col 0).val ≠ (col 4).val := fun h => hcol (0, 4) (by decide) (Fin.ext h)
  have h06 : (col 0).val ≠ (col 6).val := fun h => hcol (0, 6) (by decide) (Fin.ext h)
  have h07 : (col 0).val ≠ (col 7).val := fun h => hcol (0, 7) (by decide) (Fin.ext h)
  have h13 : (col 1).val ≠ (col 3).val := fun h => hcol (1, 3) (by decide) (Fin.ext h)
  have h14 : (col 1).val ≠ (col 4).val := fun h => hcol (1, 4) (by decide) (Fin.ext h)
  have h18 : (col 1).val ≠ (col 8).val := fun h => hcol (1, 8) (by decide) (Fin.ext h)
  have h23 : (col 2).val ≠ (col 3).val := fun h => hcol (2, 3) (by decide) (Fin.ext h)
  have h24 : (col 2).val ≠ (col 4).val := fun h => hcol (2, 4) (by decide) (Fin.ext h)
  have h25 : (col 2).val ≠ (col 5).val := fun h => hcol (2, 5) (by decide) (Fin.ext h)
  have h27 : (col 2).val ≠ (col 7).val := fun h => hcol (2, 7) (by decide) (Fin.ext h)
  have h34 : (col 3).val ≠ (col 4).val := fun h => hcol (3, 4) (by decide) (Fin.ext h)
  have h35 : (col 3).val ≠ (col 5).val := fun h => hcol (3, 5) (by decide) (Fin.ext h)
  have h36 : (col 3).val ≠ (col 6).val := fun h => hcol (3, 6) (by decide) (Fin.ext h)
  have h48 : (col 4).val ≠ (col 8).val := fun h => hcol (4, 8) (by decide) (Fin.ext h)
  have h56 : (col 5).val ≠ (col 6).val := fun h => hcol (5, 6) (by decide) (Fin.ext h)
  have h69 : (col 6).val ≠ (col 9).val := fun h => hcol (6, 9) (by decide) (Fin.ext h)
  have h79 : (col 7).val ≠ (col 9).val := fun h => hcol (7, 9) (by decide) (Fin.ext h)
  have h89 : (col 8).val ≠ (col 9).val := fun h => hcol (8, 9) (by decide) (Fin.ext h)
  have b0 := (col 0).isLt
  have b1 := (col 1).isLt
  have b2 := (col 2).isLt
  have b3 := (col 3).isLt
  have b4 := (col 4).isLt
  have b5 := (col 5).isLt
  have b6 := (col 6).isLt
  have b7 := (col 7).isLt
  have b8 := (col 8).isLt
  have b9 := (col 9).isLt
  have e5 : (col 5).val = (col 4).val := by omega
  have e6 : (col 6).val = (col 2).val := by omega
  have e1 : (col 1).val = (col 2).val := by omega
  have e8 : (col 8).val = (col 3).val := by omega
  have e0 : (col 0).val = (col 3).val := by omega
  have e7 : (col 7).val = (col 4).val := by omega
  omega
