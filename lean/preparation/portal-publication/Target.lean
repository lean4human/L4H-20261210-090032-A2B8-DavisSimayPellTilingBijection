import Mathlib

/-- A red unit square is represented by none. A white tile stores its positive length. -/
abbrev DavisSimayRedWhiteTile := Option ℕ+

def davisSimayRedWhiteTileLength : DavisSimayRedWhiteTile → ℕ
  | none => 1
  | some length => length.val

/-- The disjoint union of the constrained red and white tilings of n + 1 cells. -/
def DavisSimaySourceTilings (n : ℕ) : Type :=
  Σ i : Fin (n / 4 + 1),
    { tiles : List DavisSimayRedWhiteTile //
      (tiles.map davisSimayRedWhiteTileLength).sum = n + 1 ∧
      tiles.count none = 2 * i.val + 1 ∧
      2 * i.val ≤ tiles.length ∧
      none ∉ tiles.reverse.take (2 * i.val) }

/-- A domino is represented by none. A unit square stores one of two colors. -/
abbrev DavisSimayPellTile := Option Bool

def davisSimayPellTileLength : DavisSimayPellTile → ℕ
  | none => 2
  | some _ => 1

def DavisSimayPellTilings (n : ℕ) : Type :=
  { tiles : List DavisSimayPellTile // (tiles.map davisSimayPellTileLength).sum = n }

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, Nonempty (DavisSimaySourceTilings n ≃ DavisSimayPellTilings n)
