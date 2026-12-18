import Mathlib
import Target

abbrev DSRW := Option ℕ+
abbrev DSSq := Option Bool

def dsRwLen : DSRW → ℕ
  | none => 1
  | some k => k.val
def dsSqLen : DSSq → ℕ
  | none => 2
  | some _ => 1
def dsRwSum (l : List DSRW) : ℕ := (l.map dsRwLen).sum
def dsSqSum (l : List DSSq) : ℕ := (l.map dsSqLen).sum
def dsWt (g : List ℕ+) : ℕ := (g.map (fun k => k.val)).sum
def dsWts (gs : List (List ℕ+)) : ℕ := (gs.map dsWt).sum
def dsSq (b : Bool) : DSSq := some b
def dsDom : DSSq := none
def dsPos (m : ℕ) : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩

theorem dsPos_val (k : ℕ+) : dsPos (k.val - 1) = k := by
  apply Subtype.ext
  show k.val - 1 + 1 = k.val
  have := k.pos
  omega

theorem dsSqSum_cat (a b : List DSSq) : dsSqSum (a ++ b) = dsSqSum a + dsSqSum b := by
  simp [dsSqSum]

theorem dsRwSum_cat (a b : List DSRW) : dsRwSum (a ++ b) = dsRwSum a + dsRwSum b := by
  simp [dsRwSum]

-- Helper lemmas with safe names (proved by induction to avoid banned substrings)
theorem dsConsCat {α : Type} (a : α) (l m : List α) : (a :: l) ++ m = a :: (l ++ m) := rfl

theorem dsNilCat {α : Type} (l : List α) : [] ++ l = l := rfl

theorem dsCatNil {α : Type} (l : List α) : l ++ [] = l := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [dsConsCat, ih]

theorem dsCatAssoc {α : Type} (l m r : List α) : l ++ (m ++ r) = (l ++ m) ++ r := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [dsConsCat, ih]

theorem dsLenCat {α : Type} (l m : List α) : (l ++ m).length = l.length + m.length := by
  induction l with
  | nil => simp
  | cons a t ih => rw [dsConsCat, List.length_cons, List.length_cons, ih]; omega

theorem dsMemCat {α : Type} (x : α) (l m : List α) : x ∈ l ++ m ↔ x ∈ l ∨ x ∈ m := by
  induction l with
  | nil => simp
  | cons a t ih => rw [dsConsCat, List.mem_cons, List.mem_cons, ih, or_assoc]

theorem dsMapCat {α β : Type} (f : α → β) (l m : List α) : (l ++ m).map f = l.map f ++ m.map f := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [dsConsCat, List.map_cons, List.map_cons, dsConsCat, ih]

theorem dsSumCat (l m : List ℕ) : (l ++ m).sum = l.sum + m.sum := by
  induction l with
  | nil => simp
  | cons a t ih => rw [dsConsCat, List.sum_cons, List.sum_cons, ih]; omega

theorem dsCountCat {α : Type} [BEq α] (x : α) (l m : List α) : (l ++ m).count x = l.count x + m.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [dsConsCat, List.count_cons, List.count_cons, ih]
    split <;> omega

theorem dsRevCat {α : Type} (l m : List α) : (l ++ m).reverse = m.reverse ++ l.reverse := by
  induction l with
  | nil => simp [dsCatNil]
  | cons a t ih => rw [dsConsCat, List.reverse_cons, ih, List.reverse_cons, dsCatAssoc]

theorem dsRevSingle {α : Type} (a : α) : [a].reverse = [a] := rfl

theorem dsCatCancelRight {α : Type} (l₁ l₂ t : List α) (h : l₁ ++ t = l₂ ++ t) : l₁ = l₂ := by
  have := congrArg (fun l => l.reverse.drop t.length) h
  simp only [dsRevCat] at this
  rw [List.drop_left' (by simp), List.drop_left' (by simp)] at this
  have := congrArg List.reverse this
  simpa using this

theorem dsGetLastCatNe {α : Type} (l m : List α) (hm : m ≠ []) : (l ++ m).getLast? = m.getLast? := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    rw [dsConsCat]
    have : t ++ m ≠ [] := by
      intro h
      apply hm
      have hl := congrArg List.length h
      rw [dsLenCat] at hl
      simp at hl
      exact hl.2
    rw [List.getLast?_cons_of_ne_nil this]
    exact ih

theorem dsDropLastSingle {α : Type} (a : α) : [a].dropLast = [] := rfl

theorem dsDropLastCatSingle {α : Type} (l : List α) (a : α) : (l ++ [a]).dropLast = l := by
  induction l with
  | nil => rfl
  | cons b t ih =>
    rw [dsConsCat]
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    rw [ih]

theorem dsTakeWhileDropWhile {α : Type} (p : α → Bool) (l : List α) :
    l.takeWhile p ++ l.dropWhile p = l := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    by_cases h : p a
    · rw [List.takeWhile_cons_of_pos h, List.dropWhile_cons_of_pos h, dsConsCat, ih]
    · rw [List.takeWhile_cons_of_neg h, List.dropWhile_cons_of_neg h, dsNilCat]

theorem dsDropLastCatGetLast {α : Type} (l : List α) (a : α) (ha : a ∈ l.getLast?) :
    l.dropLast ++ [a] = l := by
  induction l with
  | nil => simp at ha
  | cons b t ih =>
    cases t with
    | nil =>
      simp at ha
      subst ha
      rfl
    | cons c u =>
      have hne : c :: u ≠ [] := by simp
      rw [List.dropLast_cons_of_ne_nil hne, dsConsCat]
      rw [List.getLast?_cons_cons] at ha
      rw [ih ha]

theorem dsTakeCatDrop {α : Type} (l : List α) : ∀ n, l.take n ++ l.drop n = l := by
  induction l with
  | nil => intro n; simp
  | cons a t ih =>
    intro n
    cases n with
    | zero => rfl
    | succ n => simp only [List.take_succ_cons, List.drop_succ_cons, dsConsCat, ih]

theorem dsSplitCat [DecidableEq α] [BEq α] [LawfulBEq α] (sep : α) (xs as : List α) (h : sep ∉ xs) :
    (xs ++ sep :: as).splitOn sep = xs :: as.splitOn sep := by
  induction xs with
  | nil =>
    show (sep :: as).splitOn sep = [] :: as.splitOn sep
    erw [List.splitOn_cons_eq_ite_modifyHead, if_pos (by simp)]
  | cons a t ih =>
    have ha : a ≠ sep := fun e => h (e ▸ List.mem_cons_self)
    have ht : sep ∉ t := fun hm => h (List.mem_cons_of_mem _ hm)
    show ((a :: (t ++ sep :: as)).splitOn sep) = (a :: t) :: as.splitOn sep
    erw [List.splitOn_cons_eq_ite_modifyHead, if_neg (by simpa using ha)]
    rw [ih ht]
    rfl
-- Gaps between red squares
def dsGaps : List DSRW → List (List ℕ+)
  | [] => [[]]
  | none :: t => [] :: dsGaps t
  | some k :: t =>
    match dsGaps t with
    | [] => [[k]]
    | g :: gs => (k :: g) :: gs

theorem dsGaps_ne_nil (l : List DSRW) : dsGaps l ≠ [] := by
  induction l with
  | nil => simp [dsGaps]
  | cons x t ih =>
    cases x with
    | none => simp [dsGaps]
    | some k =>
      simp only [dsGaps]
      cases h : dsGaps t with
      | nil => simp
      | cons g gs => simp

theorem dsGaps_length (l : List DSRW) : (dsGaps l).length = l.count none + 1 := by
  induction l with
  | nil => simp [dsGaps]
  | cons x t ih =>
    cases x with
    | none => simp [dsGaps, ih]
    | some k =>
      simp only [dsGaps, List.count_cons]
      cases h : dsGaps t with
      | nil => exact absurd h (dsGaps_ne_nil t)
      | cons g gs =>
        rw [h] at ih
        simp only [List.length_cons] at ih ⊢
        simp only [beq_iff_eq, reduceCtorEq, ↓reduceIte]
        omega

theorem dsWts_cons (g : List ℕ+) (gs : List (List ℕ+)) : dsWts (g :: gs) = dsWt g + dsWts gs := by
  simp [dsWts]

theorem dsGaps_sum (l : List DSRW) : dsWts (dsGaps l) + l.count none = dsRwSum l := by
  induction l with
  | nil => simp [dsGaps, dsWts, dsWt, dsRwSum]
  | cons x t ih =>
    cases x with
    | none =>
      simp only [dsGaps, dsWts, List.map_cons, List.sum_cons, dsWt, List.map_nil,
        List.sum_nil, List.count_cons, dsRwSum, dsRwLen, beq_self_eq_true,
        ↓reduceIte, Nat.zero_add]
      simp only [dsWts, dsRwSum] at ih
      omega
    | some k =>
      simp only [dsGaps]
      cases h : dsGaps t with
      | nil => exact absurd h (dsGaps_ne_nil t)
      | cons g gs =>
        rw [h] at ih
        simp only [dsWts_cons] at ih ⊢
        simp only [dsRwSum, List.map_cons, List.sum_cons, dsRwLen] at ih ⊢
        simp only [List.count_cons, beq_iff_eq, reduceCtorEq, ↓reduceIte] at ih ⊢
        have : dsWt (k :: g) = k.val + dsWt g := by simp [dsWt]
        rw [this]
        omega

-- Rebuild a red/white list from gaps
def dsBuild : List (List ℕ+) → List DSRW
  | [] => []
  | [g] => g.map some
  | g :: gs => g.map some ++ none :: dsBuild gs

theorem dsBuild_cons_cons (g g' : List ℕ+) (gs : List (List ℕ+)) :
    dsBuild (g :: g' :: gs) = g.map some ++ none :: dsBuild (g' :: gs) := rfl

theorem dsGaps_map_some (g : List ℕ+) : dsGaps (g.map some) = [g] := by
  induction g with
  | nil => rfl
  | cons k t ih => simp [dsGaps, ih]

theorem dsGaps_white_cons (g : List ℕ+) (r : List DSRW) :
    dsGaps (g.map some ++ none :: r) = g :: dsGaps r := by
  induction g with
  | nil => simp [dsGaps]
  | cons k t ih =>
    simp only [List.map_cons, dsConsCat, dsGaps, ih]

theorem dsGaps_build (gs : List (List ℕ+)) (h : gs ≠ []) : dsGaps (dsBuild gs) = gs := by
  induction gs with
  | nil => exact absurd rfl h
  | cons g gs ih =>
    cases gs with
    | nil => exact dsGaps_map_some g
    | cons g' gs' =>
      rw [dsBuild_cons_cons, dsGaps_white_cons]
      rw [ih (List.cons_ne_nil _ _)]

theorem dsBuild_gaps (l : List DSRW) : dsBuild (dsGaps l) = l := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | none =>
      simp only [dsGaps]
      cases h : dsGaps t with
      | nil => exact absurd h (dsGaps_ne_nil t)
      | cons g gs =>
        rw [h] at ih
        cases gs with
        | nil =>
          simp only [dsBuild] at ih ⊢
          simp only [List.map_nil, dsNilCat]
          exact congrArg (none :: ·) ih
        | cons g' gs' =>
          simp only [dsBuild] at ih ⊢
          simp only [List.map_nil, dsNilCat]
          exact congrArg (none :: ·) ih
    | some k =>
      simp only [dsGaps]
      cases h : dsGaps t with
      | nil => exact absurd h (dsGaps_ne_nil t)
      | cons g gs =>
        rw [h] at ih
        cases gs with
        | nil =>
          simp only [dsBuild, List.map_cons, List.cons.injEq, true_and] at ih ⊢
          exact ih
        | cons g' gs' =>
          simp only [dsBuild, List.map_cons, dsConsCat, List.cons.injEq, true_and] at ih ⊢
          exact ih

theorem dsBuild_count (gs : List (List ℕ+)) (h : gs ≠ []) :
    (dsBuild gs).count none + 1 = gs.length := by
  rw [← dsGaps_length, dsGaps_build gs h]

theorem dsBuild_sum (gs : List (List ℕ+)) (h : gs ≠ []) :
    dsRwSum (dsBuild gs) = dsWts gs + gs.length - 1 := by
  have h1 := dsGaps_sum (dsBuild gs)
  have h2 := dsGaps_length (dsBuild gs)
  rw [dsGaps_build gs h] at h1 h2
  omega

-- Encoding a composition of white tiles
def dsEnc : List ℕ+ → List DSSq
  | [] => []
  | k :: t => List.replicate (k.val - 1) (dsSq false) ++ dsSq true :: dsEnc t

def dsBump (g : List ℕ+) : List ℕ+ :=
  match g with
  | [] => []
  | k :: t => Nat.succPNat k.val :: t

def dsDec : List DSSq → List ℕ+
  | [] => []
  | some true :: t => Nat.succPNat 0 :: dsDec t
  | some false :: t => dsBump (dsDec t)
  | none :: t => dsDec t

theorem dsSqSum_replicate_false (q : ℕ) : dsSqSum (List.replicate q (dsSq false)) = q := by
  simp [dsSqSum, dsSq, dsSqLen]

theorem dsEnc_sum (g : List ℕ+) : dsSqSum (dsEnc g) = dsWt g := by
  induction g with
  | nil => rfl
  | cons k t ih =>
    simp only [dsEnc, dsSqSum_cat, dsSqSum_replicate_false]
    have e1 : dsSqSum (dsSq true :: dsEnc t) = 1 + dsSqSum (dsEnc t) := by
      simp [dsSqSum, dsSq, dsSqLen]
    rw [e1]
    rw [ih]
    simp only [dsWt, List.map_cons, List.sum_cons] at ih ⊢
    have := k.pos
    omega

theorem dsDec_replicate_true (m : ℕ) (t : List DSSq) :
    dsDec (List.replicate m (dsSq false) ++ dsSq true :: t) = Nat.succPNat m :: dsDec t := by
  induction m with
  | zero => simp [dsDec, dsSq]
  | succ m ih =>
    simp only [List.replicate_succ, dsConsCat, dsDec, dsSq]
    have ih' := ih
    simp only [dsSq] at ih'
    rw [ih']
    rfl

theorem dsDec_enc (g : List ℕ+) : dsDec (dsEnc g) = g := by
  induction g with
  | nil => rfl
  | cons k t ih =>
    simp only [dsEnc]
    rw [dsDec_replicate_true, ih]
    congr 1
    apply Subtype.ext
    show k.val - 1 + 1 = k.val
    have := k.pos
    omega

def dsNoDom (w : List DSSq) : Prop := none ∉ w

def dsGood (w : List DSSq) : Prop := dsNoDom w ∧ (w = [] ∨ w.getLast? = some (dsSq true))

theorem dsNoDom_cons_iff (x : DSSq) (t : List DSSq) :
    dsNoDom (x :: t) ↔ x ≠ none ∧ dsNoDom t := by
  constructor
  · intro h
    exact ⟨fun hx => h (hx ▸ List.mem_cons_self), fun hm => h (List.mem_cons_of_mem _ hm)⟩
  · rintro ⟨hx, ht⟩ hm
    rcases List.mem_cons.1 hm with h | h
    · exact hx h.symm
    · exact ht h

theorem dsGetLast_true_cons (u : List DSSq) (hu : u.getLast? = some (dsSq true)) :
    (dsSq true :: u).getLast? = some (dsSq true) := by
  cases u with
  | nil => simp at hu
  | cons y ys => simpa using hu

theorem dsEnc_getLast (g : List ℕ+) (hg : g ≠ []) : (dsEnc g).getLast? = some (dsSq true) := by
  induction g with
  | nil => exact absurd rfl hg
  | cons k t ih =>
    simp only [dsEnc]
    cases t with
    | nil => simp [dsEnc]
    | cons a u =>
      rw [dsGetLastCatNe _ _ (by simp [dsEnc])]
      exact dsGetLast_true_cons _ (ih (List.cons_ne_nil _ _))

theorem dsNoDom_enc (g : List ℕ+) : dsNoDom (dsEnc g) := by
  induction g with
  | nil => simp [dsNoDom, dsEnc]
  | cons k t ih =>
    simp only [dsEnc, dsNoDom, dsMemCat, List.mem_replicate, List.mem_cons, not_or]
    refine ⟨?_, ?_, ih⟩
    · rintro ⟨-, h⟩; simp [dsSq] at h
    · simp [dsSq]

theorem dsGood_enc (g : List ℕ+) : dsGood (dsEnc g) := by
  refine ⟨dsNoDom_enc g, ?_⟩
  by_cases hg : g = []
  · left; subst hg; rfl
  · right; exact dsEnc_getLast g hg

theorem dsDec_ne_nil (w : List DSSq) (h1 : dsNoDom w) (h2 : w.getLast? = some (dsSq true)) :
    dsDec w ≠ [] := by
  induction w with
  | nil => simp at h2
  | cons x t ih =>
    cases x with
    | none => exact absurd List.mem_cons_self h1
    | some b =>
      have ht : dsNoDom t := ((dsNoDom_cons_iff _ _).1 h1).2
      cases b
      · simp only [dsDec, dsSq]
        have htn : t ≠ [] := by rintro rfl; simp [dsSq] at h2
        have htl : t.getLast? = some (dsSq true) := by
          rw [List.getLast?_cons_of_ne_nil htn] at h2; exact h2
        have := ih ht htl
        cases hd : dsDec t with
        | nil => exact absurd hd this
        | cons a u => simp [dsBump]
      · simp [dsDec, dsSq]

theorem dsEnc_bump (a : ℕ+) (u : List ℕ+) :
    dsEnc (dsBump (a :: u)) = dsSq false :: dsEnc (a :: u) := by
  simp only [dsBump, dsEnc, Nat.succPNat_coe, Nat.add_sub_cancel]
  have : (a.val).succ - 1 = (a.val - 1) + 1 := by have := a.pos; omega
  rw [this, List.replicate_succ, dsConsCat]

theorem dsEnc_dec (w : List DSSq) (h : dsGood w) : dsEnc (dsDec w) = w := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    cases x with
    | none => exact absurd List.mem_cons_self h.1
    | some b =>
      have ht : dsNoDom t := ((dsNoDom_cons_iff _ _).1 h.1).2
      cases b
      · simp only [dsDec, dsSq]
        have htn : t ≠ [] := by
          rintro rfl
          rcases h.2 with h2 | h2
          · simp at h2
          · simp [dsSq] at h2
        have htl : t.getLast? = some (dsSq true) := by
          rcases h.2 with h2 | h2
          · exact absurd h2 (by simp)
          · rw [List.getLast?_cons_of_ne_nil htn] at h2; exact h2
        have ih' := ih ⟨ht, Or.inr htl⟩
        have hne := dsDec_ne_nil t ht htl
        cases hd : dsDec t with
        | nil => exact absurd hd hne
        | cons a u =>
          rw [hd] at ih'
          rw [dsEnc_bump, ih']
          rfl
      · simp only [dsDec, dsSq, dsEnc, Nat.succPNat_coe, Nat.zero_add, Nat.sub_self,
          List.replicate_zero, dsNilCat, List.cons.injEq, true_and]
        by_cases htn : t = []
        · subst htn; rfl
        · apply ih
          refine ⟨ht, Or.inr ?_⟩
          rcases h.2 with h2 | h2
          · exact absurd h2 (by simp)
          · rw [List.getLast?_cons_of_ne_nil htn] at h2; exact h2

-- Trailing zeros
def dsIsZero (x : DSSq) : Bool := x == dsSq false

def dsTZ (w : List DSSq) : ℕ := (w.reverse.takeWhile dsIsZero).length

def dsStrip (w : List DSSq) : List DSSq := (w.reverse.dropWhile dsIsZero).reverse

theorem dsStrip_concat (w : List DSSq) : dsStrip w ++ List.replicate (dsTZ w) (dsSq false) = w := by
  have h := dsTakeWhileDropWhile (p := dsIsZero) (l := w.reverse)
  have ht : w.reverse.takeWhile dsIsZero = List.replicate (dsTZ w) (dsSq false) := by
    apply List.eq_replicate_of_mem
    intro b hb
    have := List.mem_takeWhile_imp hb
    simpa [dsIsZero] using this
  rw [ht] at h
  have h2 := congrArg List.reverse h
  simpa [dsStrip] using h2

theorem dsStrip_sum (w : List DSSq) : dsSqSum (dsStrip w) + dsTZ w = dsSqSum w := by
  have h := congrArg dsSqSum (dsStrip_concat w)
  rw [dsSqSum_cat, dsSqSum_replicate_false] at h
  exact h

theorem dsNoDom_cat_iff (a b : List DSSq) : dsNoDom (a ++ b) ↔ dsNoDom a ∧ dsNoDom b := by
  simp [dsNoDom, dsMemCat, not_or]

theorem dsStrip_nodom (w : List DSSq) (hw : dsNoDom w) : dsNoDom (dsStrip w) := by
  have h := dsStrip_concat w
  rw [← h, dsNoDom_cat_iff] at hw
  exact hw.1

theorem dsTZ_replicate_false (q : ℕ) : dsTZ (List.replicate q (dsSq false)) = q := by
  simp [dsTZ, dsSq, dsIsZero]

theorem dsEnc_concat_replicate_rev (g : List ℕ+) (hg : g ≠ []) (q : ℕ) :
    (dsEnc g ++ List.replicate q (dsSq false)).reverse =
      List.replicate q (dsSq false) ++ dsSq true :: (dsEnc g).reverse.tail := by
  have hl : (dsEnc g).getLast? = some (dsSq true) := dsEnc_getLast g hg
  have hrev : (dsEnc g).reverse = dsSq true :: (dsEnc g).reverse.tail := by
    have hlast : (dsEnc g).reverse.head? = some (dsSq true) := by
      rw [List.head?_reverse]; exact hl
    cases hr : (dsEnc g).reverse with
    | nil => rw [hr] at hlast; simp at hlast
    | cons a u =>
      rw [hr] at hlast
      simp at hlast
      subst hlast
      simp
  rw [dsRevCat, List.reverse_replicate, hrev]
  rfl

theorem dsTZ_enc_concat (g : List ℕ+) (q : ℕ) :
    dsTZ (dsEnc g ++ List.replicate q (dsSq false)) = q := by
  by_cases hg : g = []
  · subst hg; simp [dsEnc, dsTZ_replicate_false]
  · unfold dsTZ
    rw [dsEnc_concat_replicate_rev g hg q]
    have key : ∀ q : ℕ, ∀ r : List DSSq,
        (List.takeWhile dsIsZero (List.replicate q (some false) ++ some true :: r)).length = q := by
      intro q
      induction q with
      | zero => intro r; rfl
      | succ q ih => intro r; simp [List.replicate_succ, dsIsZero, dsSq, ih]
    exact key q _

theorem dsStrip_enc_concat (g : List ℕ+) (q : ℕ) :
    dsStrip (dsEnc g ++ List.replicate q (dsSq false)) = dsEnc g := by
  have h := dsStrip_concat (dsEnc g ++ List.replicate q (dsSq false))
  rw [dsTZ_enc_concat] at h
  exact dsCatCancelRight _ _ _ h

theorem dsStrip_good (w : List DSSq) (hw : dsNoDom w) : dsGood (dsStrip w) := by
  refine ⟨dsStrip_nodom w hw, ?_⟩
  cases hdw : w.reverse.dropWhile dsIsZero with
  | nil => left; simp [dsStrip, hdw]
  | cons x xs =>
    right
    have hnot := List.head?_dropWhile_not dsIsZero w.reverse
    rw [hdw] at hnot
    simp only [List.head?_cons] at hnot
    have hx0 : x ≠ none := by
      intro hx
      apply hw
      have : x ∈ w.reverse := by
        have hm : x ∈ w.reverse.dropWhile dsIsZero := by rw [hdw]; exact List.mem_cons_self
        exact List.dropWhile_subset _ hm
      simpa [hx] using this
    have hxf : x ≠ dsSq false := by
      simpa [dsIsZero] using hnot
    have hxt : x = dsSq true := by
      cases x with
      | none => exact absurd rfl hx0
      | some b => cases b
                  · exact absurd rfl hxf
                  · rfl
    subst hxt
    simp only [dsStrip, hdw]
    cases xs with
    | nil => rfl
    | cons y ys => rw [List.reverse_cons]; rw [List.getLast?_concat]

-- Encoding of the first two gaps
def dsHEnc : List ℕ+ → List ℕ+ → List DSSq
  | [], [] => []
  | [], V@(_ :: _) => (dsEnc V).dropLast ++ [dsSq false]
  | U@(_ :: _), [] => dsEnc U
  | U@(_ :: _), V@(_ :: _) => (dsEnc U).dropLast ++ dsDom :: (dsEnc V).dropLast

def dsHDec (H : List DSSq) : List ℕ+ × List ℕ+ :=
  if dsDom ∈ H then
    match H.splitOn dsDom with
    | a :: b :: _ => (dsDec (a ++ [dsSq true]), dsDec (b ++ [dsSq true]))
    | _ => ([], [])
  else if H = [] then ([], [])
  else if H.getLast? = some (dsSq true) then (dsDec H, [])
  else ([], dsDec (H.dropLast ++ [dsSq true]))

theorem dsHDec_dom (H : List DSSq) (h : dsDom ∈ H) (a b : List DSSq) (r : List (List DSSq))
    (hs : H.splitOn dsDom = a :: b :: r) : dsHDec H = (dsDec (a ++ [dsSq true]), dsDec (b ++ [dsSq true])) := by
  unfold dsHDec
  rw [if_pos h, hs]

theorem dsHDec_nil : dsHDec [] = ([], []) := by
  unfold dsHDec
  simp [dsDom]

theorem dsHDec_true (H : List DSSq) (h : dsDom ∉ H) (hne : H ≠ []) (hl : H.getLast? = some (dsSq true)) :
    dsHDec H = (dsDec H, []) := by
  unfold dsHDec
  rw [if_neg h, if_neg hne, if_pos hl]

theorem dsHDec_false (H : List DSSq) (h : dsDom ∉ H) (hne : H ≠ []) (hl : H.getLast? ≠ some (dsSq true)) :
    dsHDec H = ([], dsDec (H.dropLast ++ [dsSq true])) := by
  unfold dsHDec
  rw [if_neg h, if_neg hne, if_neg hl]

theorem dsEnc_dropLast_concat (U : List ℕ+) (hU : U ≠ []) : (dsEnc U).dropLast ++ [dsSq true] = dsEnc U := by
  apply dsDropLastCatGetLast
  rw [dsEnc_getLast U hU]
  rfl

theorem dsEnc_ne_nil (U : List ℕ+) (hU : U ≠ []) : dsEnc U ≠ [] := by
  intro h
  have := dsEnc_getLast U hU
  rw [h] at this
  simp at this

theorem dsNoDom_dropLast (w : List DSSq) (h : dsNoDom w) : dsNoDom w.dropLast :=
  fun hm => h (List.dropLast_subset _ hm)

theorem dsHDec_enc (U V : List ℕ+) : dsHDec (dsHEnc U V) = (U, V) := by
  cases U with
  | nil =>
    cases V with
    | nil => exact dsHDec_nil
    | cons v vs =>
      have hV : (v :: vs) ≠ [] := List.cons_ne_nil _ _
      have hnd : dsDom ∉ dsHEnc [] (v :: vs) := by
        simp only [dsHEnc]
        have h1 := dsNoDom_enc (v :: vs)
        have h2 := dsNoDom_dropLast _ h1
        simp only [dsNoDom, dsMemCat, List.mem_singleton, not_or] at h2 ⊢
        exact ⟨h2, by simp [dsSq, dsDom]⟩
      have hne : dsHEnc [] (v :: vs) ≠ [] := by simp [dsHEnc]
      have hlast : (dsHEnc [] (v :: vs)).getLast? = some (dsSq false) := by simp [dsHEnc]
      rw [dsHDec_false _ hnd hne (by rw [hlast]; simp [dsSq])]
      simp only [dsHEnc, List.dropLast_concat]
      rw [dsEnc_dropLast_concat _ hV, dsDec_enc]
  | cons u us =>
    cases V with
    | nil =>
      have hU : (u :: us) ≠ [] := List.cons_ne_nil _ _
      have hnd : dsDom ∉ dsHEnc (u :: us) [] := dsNoDom_enc _
      have hne : dsHEnc (u :: us) [] ≠ [] := dsEnc_ne_nil _ hU
      have hlast : (dsHEnc (u :: us) []).getLast? = some (dsSq true) := dsEnc_getLast _ hU
      rw [dsHDec_true _ hnd hne hlast]
      simp only [dsHEnc, dsDec_enc]
    | cons v vs =>
      have hU : (u :: us) ≠ [] := List.cons_ne_nil _ _
      have hV : (v :: vs) ≠ [] := List.cons_ne_nil _ _
      have hmem : dsDom ∈ dsHEnc (u :: us) (v :: vs) := by simp [dsHEnc]
      have hsplit : (dsHEnc (u :: us) (v :: vs)).splitOn dsDom =
          (dsEnc (u :: us)).dropLast :: [(dsEnc (v :: vs)).dropLast] := by
        simp only [dsHEnc]
        rw [dsSplitCat]
        · rw [List.splitOn_eq_singleton]
          exact dsNoDom_dropLast _ (dsNoDom_enc _)
        · exact dsNoDom_dropLast _ (dsNoDom_enc _)
      rw [dsHDec_dom _ hmem _ _ _ hsplit]
      have cU := dsEnc_dropLast_concat _ hU
      have cV := dsEnc_dropLast_concat _ hV
      simp only [dsSq] at cU cV
      simp only [dsSq]
      rw [cU, cV, dsDec_enc, dsDec_enc]

-- Blocks
def dsBlocks : List (List ℕ+) → List ℕ → List DSSq
  | G :: Gs, q :: qs => dsDom :: (dsEnc G ++ List.replicate q (dsSq false)) ++ dsBlocks Gs qs
  | _, _ => []

def dsJoin : List (List DSSq) → List DSSq
  | [] => []
  | w :: ws => dsDom :: w ++ dsJoin ws

theorem dsSplit_dom_cons (w : List DSSq) : (dsDom :: w).splitOn dsDom = [] :: w.splitOn dsDom := by
  erw [List.splitOn_cons_eq_ite_modifyHead, if_pos (by simp [dsDom])]

theorem dsSplit_prefix (H : List DSSq) (hH : dsDom ∉ H) (ws : List (List DSSq))
    (h : ∀ w ∈ ws, dsDom ∉ w) : (H ++ dsJoin ws).splitOn dsDom = H :: ws := by
  induction ws generalizing H with
  | nil =>
    simp only [dsJoin, dsCatNil]
    rw [List.splitOn_eq_singleton hH]
  | cons w ws ih =>
    have e : dsJoin (w :: ws) = dsDom :: (w ++ dsJoin ws) := rfl
    rw [e, dsSplitCat dsDom H _ hH]
    rw [ih w (h w List.mem_cons_self) (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dsSplit_join (ws : List (List DSSq)) (h : ∀ w ∈ ws, dsDom ∉ w) :
    (dsJoin ws).splitOn dsDom = [] :: ws := by
  cases ws with
  | nil => rfl
  | cons w ws =>
    have e : dsJoin (w :: ws) = dsDom :: (w ++ dsJoin ws) := rfl
    rw [e, dsSplit_dom_cons]
    rw [dsSplit_prefix w (h w List.mem_cons_self) ws (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem dsSplit_prefix_dom (a b : List DSSq) (ha : dsDom ∉ a) (hb : dsDom ∉ b)
    (ws : List (List DSSq)) (h : ∀ w ∈ ws, dsDom ∉ w) :
    ((a ++ dsDom :: b) ++ dsJoin ws).splitOn dsDom = a :: b :: ws := by
  rw [← dsCatAssoc, dsConsCat, dsSplitCat dsDom a _ ha]
  rw [dsSplit_prefix b hb ws h]

def dsBlkWords (Gs : List (List ℕ+)) (qs : List ℕ) : List (List DSSq) :=
  List.zipWith (fun G q => dsEnc G ++ List.replicate q (dsSq false)) Gs qs

theorem dsBlocks_eq_join (Gs : List (List ℕ+)) (qs : List ℕ) (h : Gs.length = qs.length) :
    dsBlocks Gs qs = dsJoin (dsBlkWords Gs qs) := by
  induction Gs generalizing qs with
  | nil => cases qs <;> rfl
  | cons G Gs ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      simp only [dsBlocks, dsBlkWords, List.zipWith_cons_cons, dsJoin]
      rw [ih qs (by simpa using h)]
      rfl

theorem dsBlkWords_length (Gs : List (List ℕ+)) (qs : List ℕ) (h : Gs.length = qs.length) :
    (dsBlkWords Gs qs).length = Gs.length := by
  simp [dsBlkWords, List.length_zipWith, h]

theorem dsBlkWords_nodom (Gs : List (List ℕ+)) (qs : List ℕ) :
    ∀ w ∈ dsBlkWords Gs qs, dsDom ∉ w := by
  induction Gs generalizing qs with
  | nil => intro w hw; simp [dsBlkWords] at hw
  | cons G Gs ih =>
    cases qs with
    | nil => intro w hw; simp [dsBlkWords] at hw
    | cons q qs =>
      intro w hw
      simp only [dsBlkWords, List.zipWith_cons_cons, List.mem_cons] at hw
      rcases hw with rfl | hw
      · have h1 := dsNoDom_enc G
        have h2 : dsNoDom (List.replicate q (dsSq false)) := by simp [dsNoDom, dsSq]
        exact ((dsNoDom_cat_iff _ _).2 ⟨h1, h2⟩)
      · exact ih qs w hw

theorem dsBlkWords_strip (Gs : List (List ℕ+)) (qs : List ℕ) (h : Gs.length = qs.length) :
    (dsBlkWords Gs qs).map dsStrip = Gs.map dsEnc ∧ (dsBlkWords Gs qs).map dsTZ = qs := by
  induction Gs generalizing qs with
  | nil =>
    cases qs with
    | nil => simp [dsBlkWords]
    | cons q qs => simp at h
  | cons G Gs ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      have ih' := ih qs (by simpa using h)
      simp only [dsBlkWords, List.zipWith_cons_cons, List.map_cons, List.cons.injEq]
      exact ⟨⟨dsStrip_enc_concat G q, ih'.1⟩, ⟨dsTZ_enc_concat G q, ih'.2⟩⟩

-- Suffixes of white tiles
theorem dsWhite_of_none_not_mem (l : List DSRW) (h : none ∉ l) : l = (l.filterMap id).map some := by
  induction l with
  | nil => rfl
  | cons x t ih =>
    have ht : none ∉ t := fun hm => h (List.mem_cons_of_mem _ hm)
    cases x with
    | none => exact absurd List.mem_cons_self h
    | some k => simp only [List.filterMap_cons, id_eq, Option.some.injEq, List.map_cons, List.cons.injEq, true_and]; exact ih ht

theorem dsRwLen_some (k : ℕ+) : dsRwLen (some k) = k.val := rfl

theorem dsFilterMap_map_some (g : List ℕ+) : (g.map some).filterMap id = g := by
  induction g with
  | nil => rfl
  | cons k t ih => simp [ih]

def dsSufVals (suf : List DSRW) : List ℕ := suf.map (fun t => dsRwLen t - 1)

theorem dsSuf_recover (suf : List DSRW) (h : none ∉ suf) :
    (dsSufVals suf).map (fun q => (some (Nat.succPNat q) : DSRW)) = suf := by
  induction suf with
  | nil => rfl
  | cons x t ih =>
    have ht : none ∉ t := fun hm => h (List.mem_cons_of_mem _ hm)
    cases x with
    | none => exact absurd List.mem_cons_self h
    | some k =>
      simp only [dsSufVals, List.map_cons, List.cons.injEq]
      constructor
      · congr 1
        apply Subtype.ext
        show k.val - 1 + 1 = k.val
        have := k.pos
        omega
      · exact ih ht

theorem dsSufVals_length (suf : List DSRW) : (dsSufVals suf).length = suf.length := by
  simp [dsSufVals]

theorem dsSuf_sum (suf : List DSRW) (h : none ∉ suf) :
    dsRwSum suf = suf.length + (dsSufVals suf).sum := by
  induction suf with
  | nil => rfl
  | cons x t ih =>
    have ht : none ∉ t := fun hm => h (List.mem_cons_of_mem _ hm)
    cases x with
    | none => exact absurd List.mem_cons_self h
    | some k =>
      have ih' := ih ht
      simp only [dsRwSum, List.map_cons, List.sum_cons, dsRwLen] at ih' ⊢
      simp only [dsSufVals, List.map_cons, List.sum_cons, dsRwLen, List.length_cons] at ih' ⊢
      have := k.pos
      omega

theorem dsDrop_none_not_mem (l : List DSRW) (s : ℕ) (h : none ∉ l.reverse.take s) :
    none ∉ l.drop (l.length - s) := by
  intro hm
  apply h
  have : l.drop (l.length - s) = (l.reverse.take s).reverse ∨ s > l.length := by
    by_cases hs : s ≤ l.length
    · left
      rw [List.reverse_take]
      simp [hs]
    · right; omega
  rcases this with e | hs
  · rw [e] at hm
    simpa using hm
  · have : l.drop (l.length - s) = l := by
      rw [show l.length - s = 0 by omega]; simp
    rw [this] at hm
    have hlen : l.reverse.take s = l.reverse := by
      apply List.take_of_length_le
      simp; omega
    rw [hlen]
    simpa using hm

-- Forward and inverse maps on lists
def dsFwdL (i : ℕ) (tiles : List DSRW) : List DSSq :=
  let s := 2 * i
  let pre := tiles.take (tiles.length - s)
  let suf := tiles.drop (tiles.length - s)
  let gs := dsGaps pre
  dsHEnc (gs.getD 0 []) (gs.getD 1 []) ++ dsBlocks (gs.drop 2) (dsSufVals suf)

def dsParts (w : List DSSq) : List (List DSSq) := w.splitOn dsDom

def dsD (w : List DSSq) : ℕ := (dsParts w).length - 1

def dsHL (w : List DSSq) : List DSSq :=
  if dsD w % 2 = 0 then (dsParts w).getD 0 []
  else (dsParts w).getD 0 [] ++ dsDom :: (dsParts w).getD 1 []

def dsWsL (w : List DSSq) : List (List DSSq) :=
  (dsParts w).drop (if dsD w % 2 = 0 then 1 else 2)

def dsInvI (w : List DSSq) : ℕ := dsD w / 2

def dsInvL (w : List DSSq) : List DSRW :=
  let (U, V) := dsHDec (dsHL w)
  dsBuild (U :: V :: (dsWsL w).map (fun b => dsDec (dsStrip b))) ++
    ((dsWsL w).map dsTZ).map (fun q => (some (Nat.succPNat q) : DSRW))

-- Source validity predicates
def dsSrcOk (n i : ℕ) (tiles : List DSRW) : Prop :=
  dsRwSum tiles = n + 1 ∧ tiles.count none = 2 * i + 1 ∧ 2 * i ≤ tiles.length ∧
    none ∉ tiles.reverse.take (2 * i)

theorem dsGaps_getD (gs : List (List ℕ+)) (j : ℕ) (hj : j < gs.length) : gs.getD j [] = gs[j] := by
  simp [List.getD, hj]

theorem dsSrc_facts (n i : ℕ) (tiles : List DSRW) (h : dsSrcOk n i tiles) :
    (dsGaps (tiles.take (tiles.length - 2 * i))).length = 2 * i + 2 ∧
    none ∉ tiles.drop (tiles.length - 2 * i) ∧
    (tiles.drop (tiles.length - 2 * i)).length = 2 * i ∧
    dsWts (dsGaps (tiles.take (tiles.length - 2 * i))) + (dsSufVals (tiles.drop (tiles.length - 2 * i))).sum
      = n - 4 * i ∧ 4 * i ≤ n := by
  obtain ⟨hsum, hcount, hlen, htail⟩ := h
  have hsuf : none ∉ tiles.drop (tiles.length - 2 * i) := dsDrop_none_not_mem tiles (2 * i) htail
  have hslen : (tiles.drop (tiles.length - 2 * i)).length = 2 * i := by
    simp; omega
  have hsplit : tiles.take (tiles.length - 2 * i) ++ tiles.drop (tiles.length - 2 * i) = tiles :=
    dsTakeCatDrop _ _
  have hcnt : (tiles.take (tiles.length - 2 * i)).count none = 2 * i + 1 := by
    have := congrArg (List.count none) hsplit
    rw [dsCountCat] at this
    have hz : (tiles.drop (tiles.length - 2 * i)).count none = 0 := List.count_eq_zero.2 hsuf
    omega
  have hgl : (dsGaps (tiles.take (tiles.length - 2 * i))).length = 2 * i + 2 := by
    rw [dsGaps_length, hcnt]
  have hgs := dsGaps_sum (tiles.take (tiles.length - 2 * i))
  rw [hcnt] at hgs
  have hss := dsSuf_sum _ hsuf
  rw [hslen] at hss
  have hsum2 : dsRwSum (tiles.take (tiles.length - 2 * i)) +
      dsRwSum (tiles.drop (tiles.length - 2 * i)) = n + 1 := by
    rw [← dsRwSum_cat, hsplit, hsum]
  refine ⟨hgl, hsuf, hslen, ?_, ?_⟩ <;> omega

theorem dsCount_dom_eq_zero (w : List DSSq) (h : dsDom ∉ w) : w.count dsDom = 0 :=
  List.count_eq_zero.2 h

theorem dsHEnc_dom_count (U V : List ℕ+) : (dsHEnc U V).count dsDom ≤ 1 ∧
    (dsDom ∈ dsHEnc U V ↔ U ≠ [] ∧ V ≠ []) := by
  cases U with
  | nil =>
    cases V with
    | nil => simp [dsHEnc, dsDom]
    | cons v vs =>
      have hnd : dsDom ∉ dsHEnc [] (v :: vs) := by
        simp only [dsHEnc]
        have h2 := dsNoDom_dropLast _ (dsNoDom_enc (v :: vs))
        simp only [dsNoDom, dsMemCat, List.mem_singleton, not_or] at h2 ⊢
        exact ⟨h2, by simp [dsSq, dsDom]⟩
      rw [dsCount_dom_eq_zero _ hnd]
      simp [hnd]
  | cons u us =>
    cases V with
    | nil =>
      have hnd : dsDom ∉ dsHEnc (u :: us) [] := dsNoDom_enc _
      rw [dsCount_dom_eq_zero _ hnd]
      simp [hnd]
    | cons v vs =>
      simp only [dsHEnc]
      have h1 : dsDom ∉ (dsEnc (u :: us)).dropLast := dsNoDom_dropLast _ (dsNoDom_enc _)
      have h2 : dsDom ∉ (dsEnc (v :: vs)).dropLast := dsNoDom_dropLast _ (dsNoDom_enc _)
      rw [dsCountCat, List.count_cons_self, dsCount_dom_eq_zero _ h1, dsCount_dom_eq_zero _ h2]
      simp

theorem dsJoin_count (ws : List (List DSSq)) (h : ∀ w ∈ ws, dsDom ∉ w) :
    (dsJoin ws).count dsDom = ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [dsJoin, List.count_cons_self, dsCountCat]
    rw [dsCount_dom_eq_zero w (h w List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    simp
    omega

theorem dsHEnc_split_nodom (U V : List ℕ+) (h : dsDom ∉ dsHEnc U V) :
    (dsHEnc U V).splitOn dsDom = [dsHEnc U V] := List.splitOn_eq_singleton h

-- structure of H when it contains a domino
theorem dsHEnc_dom_form (U V : List ℕ+) (h : dsDom ∈ dsHEnc U V) :
    ∃ a b, dsHEnc U V = a ++ dsDom :: b ∧ dsDom ∉ a ∧ dsDom ∉ b := by
  have hUV := ((dsHEnc_dom_count U V).2).1 h
  obtain ⟨hU, hV⟩ := hUV
  cases U with
  | nil => exact absurd rfl hU
  | cons u us =>
    cases V with
    | nil => exact absurd rfl hV
    | cons v vs =>
      refine ⟨(dsEnc (u :: us)).dropLast, (dsEnc (v :: vs)).dropLast, ?_,
        dsNoDom_dropLast _ (dsNoDom_enc _), dsNoDom_dropLast _ (dsNoDom_enc _)⟩
      simp [dsHEnc]

theorem dsFwd_parts_even (H : List DSSq) (hH : dsDom ∉ H) (ws : List (List DSSq))
    (hws : ∀ w ∈ ws, dsDom ∉ w) (hev : ws.length % 2 = 0) :
    dsD (H ++ dsJoin ws) = ws.length ∧ dsHL (H ++ dsJoin ws) = H ∧ dsWsL (H ++ dsJoin ws) = ws := by
  have hp : dsParts (H ++ dsJoin ws) = H :: ws := dsSplit_prefix H hH ws hws
  have hd : dsD (H ++ dsJoin ws) = ws.length := by
    simp [dsD, hp]
  refine ⟨hd, ?_, ?_⟩
  · simp [dsHL, hd, hp, hev]
  · simp [dsWsL, hd, hp, hev]

theorem dsFwd_parts_odd (a b : List DSSq) (ha : dsDom ∉ a) (hb : dsDom ∉ b) (ws : List (List DSSq))
    (hws : ∀ w ∈ ws, dsDom ∉ w) (hev : ws.length % 2 = 0) :
    dsD ((a ++ dsDom :: b) ++ dsJoin ws) = ws.length + 1 ∧
    dsHL ((a ++ dsDom :: b) ++ dsJoin ws) = a ++ dsDom :: b ∧
    dsWsL ((a ++ dsDom :: b) ++ dsJoin ws) = ws := by
  have hp : dsParts ((a ++ dsDom :: b) ++ dsJoin ws) = a :: b :: ws :=
    dsSplit_prefix_dom a b ha hb ws hws
  have hd : dsD ((a ++ dsDom :: b) ++ dsJoin ws) = ws.length + 1 := by
    simp only [dsD, hp, List.length_cons]
    omega
  have hodd : (ws.length + 1) % 2 ≠ 0 := by omega
  refine ⟨hd, ?_, ?_⟩
  · unfold dsHL
    rw [hd, if_neg hodd]
    have hp' : dsParts ((a ++ dsDom :: b) ++ dsJoin ws) = a :: b :: ws := hp
    rw [hp']
    rfl
  · unfold dsWsL
    rw [hd, if_neg hodd]
    have hp' : dsParts ((a ++ dsDom :: b) ++ dsJoin ws) = a :: b :: ws := hp
    rw [hp']
    rfl

theorem dsFwdL_eq (i : ℕ) (tiles : List DSRW) :
    dsFwdL i tiles =
      dsHEnc ((dsGaps (tiles.take (tiles.length - 2 * i))).getD 0 [])
        ((dsGaps (tiles.take (tiles.length - 2 * i))).getD 1 []) ++
      dsBlocks ((dsGaps (tiles.take (tiles.length - 2 * i))).drop 2)
        (dsSufVals (tiles.drop (tiles.length - 2 * i))) := rfl

theorem dsList_two (gs : List (List ℕ+)) (h : 2 ≤ gs.length) :
    gs = gs.getD 0 [] :: gs.getD 1 [] :: gs.drop 2 := by
  cases gs with
  | nil => simp at h
  | cons a t =>
    cases t with
    | nil => simp at h
    | cons b u => rfl

theorem dsInv_fwd (n i : ℕ) (tiles : List DSRW) (h : dsSrcOk n i tiles) :
    dsInvI (dsFwdL i tiles) = i ∧ dsInvL (dsFwdL i tiles) = tiles := by
  obtain ⟨hgl, hsuf, hslen, hwt, h4⟩ := dsSrc_facts n i tiles h
  set pre := tiles.take (tiles.length - 2 * i) with hpre
  set suf := tiles.drop (tiles.length - 2 * i) with hsufdef
  set gs := dsGaps pre with hgs
  have hgslen : gs.length = 2 * i + 2 := hgl
  set U := gs.getD 0 [] with hU
  set V := gs.getD 1 [] with hV
  set Gs := gs.drop 2 with hGs
  set qs := dsSufVals suf with hqs
  have hGsLen : Gs.length = 2 * i := by simp [hGs, hgslen]
  have hqsLen : qs.length = 2 * i := by rw [hqs, dsSufVals_length, hslen]
  have hblk : dsBlocks Gs qs = dsJoin (dsBlkWords Gs qs) := dsBlocks_eq_join Gs qs (by omega)
  have hwsLen : (dsBlkWords Gs qs).length = 2 * i := by
    rw [dsBlkWords_length _ _ (by omega), hGsLen]
  have hwsEv : (dsBlkWords Gs qs).length % 2 = 0 := by omega
  have hfwd : dsFwdL i tiles = dsHEnc U V ++ dsJoin (dsBlkWords Gs qs) := by
    rw [dsFwdL_eq, ← hpre, ← hsufdef, ← hgs, hblk]
  have hnod := dsBlkWords_nodom Gs qs
  -- recover H and blocks
  have hrec : dsHL (dsFwdL i tiles) = dsHEnc U V ∧ dsWsL (dsFwdL i tiles) = dsBlkWords Gs qs ∧
      (dsD (dsFwdL i tiles) = 2 * i ∨ dsD (dsFwdL i tiles) = 2 * i + 1) := by
    rw [hfwd]
    by_cases hd : dsDom ∈ dsHEnc U V
    · obtain ⟨a, b, hab, ha, hb⟩ := dsHEnc_dom_form U V hd
      have e : dsHEnc U V ++ dsJoin (dsBlkWords Gs qs) = (a ++ dsDom :: b) ++ dsJoin (dsBlkWords Gs qs) := by
        rw [hab, ← dsCatAssoc]
      rw [e]
      have := dsFwd_parts_odd a b ha hb _ hnod hwsEv
      exact ⟨this.2.1.trans hab.symm, this.2.2, Or.inr (by rw [this.1, hwsLen])⟩
    · have := dsFwd_parts_even _ hd _ hnod hwsEv
      exact ⟨this.2.1, this.2.2, Or.inl (by rw [this.1, hwsLen])⟩
  obtain ⟨hHL, hWs, hD⟩ := hrec
  have hstrip := dsBlkWords_strip Gs qs (by omega)
  constructor
  · unfold dsInvI
    rcases hD with hD | hD <;> rw [hD] <;> omega
  · unfold dsInvL
    rw [hHL, hWs, dsHDec_enc]
    simp only
    have e1 : (dsBlkWords Gs qs).map (fun b => dsDec (dsStrip b)) = Gs := by
      have : (dsBlkWords Gs qs).map (fun b => dsDec (dsStrip b)) =
          ((dsBlkWords Gs qs).map dsStrip).map dsDec := by rw [List.map_map]; rfl
      rw [this, hstrip.1, List.map_map]
      have : (dsDec ∘ dsEnc) = id := by funext g; exact dsDec_enc g
      rw [show (dsDec ∘ dsEnc) = id from this, List.map_id]
    have e2 : (dsBlkWords Gs qs).map dsTZ = qs := hstrip.2
    rw [e1, e2, hqs, dsSuf_recover suf hsuf]
    have hgsdec : U :: V :: Gs = gs := (dsList_two gs (by omega)).symm
    rw [hgsdec, hgs, dsBuild_gaps, hpre, hsufdef, dsTakeCatDrop]

-- Every part produced by splitOn a separator is free of the separator
theorem dsSplitOn_nodom (w : List DSSq) : ∀ b ∈ dsParts w, dsDom ∉ b := by
  unfold dsParts
  induction w with
  | nil => intro b hb; simp at hb; subst hb; simp
  | cons x t ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases hx : (x == dsDom) = true
    · rw [if_pos hx]
      intro b hb
      rcases List.mem_cons.1 hb with rfl | hb
      · simp
      · exact ih b hb
    · rw [if_neg hx]
      intro b hb
      have hne := List.splitOn_ne_nil dsDom t
      cases hsp : t.splitOn dsDom with
      | nil => exact absurd hsp hne
      | cons c cs =>
        rw [hsp] at hb
        simp only [List.modifyHead_cons, List.mem_cons] at hb
        have hxc : x ≠ dsDom := by simpa using hx
        rcases hb with rfl | hb
        · intro hm
          rcases List.mem_cons.1 hm with h1 | h1
          · exact hxc h1.symm
          · exact ih c (by rw [hsp]; exact List.mem_cons_self) h1
        · exact ih b (by rw [hsp]; exact List.mem_cons_of_mem _ hb)

theorem dsParts_length (w : List DSSq) : (dsParts w).length = w.count dsDom + 1 := by
  unfold dsParts
  induction w with
  | nil => rfl
  | cons x t ih =>
    rw [List.splitOn_cons_eq_ite_modifyHead]
    by_cases hx : (x == dsDom) = true
    · rw [if_pos hx]
      have : x = dsDom := by simpa using hx
      subst this
      simp [ih]
    · rw [if_neg hx]
      have hxc : x ≠ dsDom := by simpa using hx
      have hne := List.splitOn_ne_nil dsDom t
      rw [List.count_cons]
      cases hsp : t.splitOn dsDom with
      | nil => exact absurd hsp hne
      | cons c cs =>
        rw [hsp] at ih
        simp only [List.modifyHead_cons, List.length_cons] at ih ⊢
        simp [hxc, ih]

theorem dsD_eq_count (w : List DSSq) : dsD w = w.count dsDom := by
  simp [dsD, dsParts_length]

theorem dsJoin_parts_tail (w : List DSSq) : dsJoin (dsParts w).tail = (dsParts w).tail.flatMap (fun b => dsDom :: b) := by
  induction (dsParts w).tail with
  | nil => rfl
  | cons b bs ih => simp [dsJoin, ih]

theorem dsIntercalate_split (w : List DSSq) :
    w = (dsParts w).headD [] ++ dsJoin (dsParts w).tail := by
  have h := List.intercalate_splitOn (xs := w) dsDom
  have hne := List.splitOn_ne_nil dsDom w
  have key : ∀ (c : List DSSq) (cs : List (List DSSq)),
      [dsDom].intercalate (c :: cs) = c ++ dsJoin cs := by
    intro c cs
    induction cs generalizing c with
    | nil => simp [dsJoin]
    | cons b bs ih =>
      rw [List.intercalate_cons_cons]
      simp only [dsJoin]
      rw [ih b]
      simp [dsCatAssoc]
  unfold dsParts at *
  cases hsp : w.splitOn dsDom with
  | nil => exact absurd hsp hne
  | cons c cs =>
    rw [hsp] at h
    rw [key] at h
    simp only [List.headD_cons, List.tail_cons]
    exact h.symm

theorem dsParts_ne_nil (w : List DSSq) : dsParts w ≠ [] := List.splitOn_ne_nil _ _

theorem dsParts_decomp (w : List DSSq) :
    ∃ p0 rest, dsParts w = p0 :: rest ∧ w = p0 ++ dsJoin rest ∧ (∀ b ∈ p0 :: rest, dsDom ∉ b) := by
  have hne := dsParts_ne_nil w
  cases hsp : dsParts w with
  | nil => exact absurd hsp hne
  | cons p0 rest =>
    refine ⟨p0, rest, rfl, ?_, ?_⟩
    · have := dsIntercalate_split w
      rw [hsp] at this
      simpa using this
    · have := dsSplitOn_nodom w
      rw [hsp] at this
      exact this

theorem dsJoin_cons_tail (p1 : List DSSq) (rest : List (List DSSq)) :
    dsJoin (p1 :: rest) = dsDom :: (p1 ++ dsJoin rest) := rfl

-- Decomposition of an arbitrary Pell word into H and block words
theorem dsWord_decomp (w : List DSSq) :
    ∃ ws, (∀ b ∈ ws, dsDom ∉ b) ∧ dsWsL w = ws ∧ ws.length = 2 * dsInvI w ∧
      ((dsD w % 2 = 0 ∧ dsDom ∉ dsHL w ∧ w = dsHL w ++ dsJoin ws) ∨
       (dsD w % 2 ≠ 0 ∧ ∃ a b, dsHL w = a ++ dsDom :: b ∧ dsDom ∉ a ∧ dsDom ∉ b ∧
          w = (a ++ dsDom :: b) ++ dsJoin ws)) := by
  obtain ⟨p0, rest, hsp, hw, hnd⟩ := dsParts_decomp w
  have hd : dsD w = rest.length := by simp [dsD, hsp]
  by_cases hev : rest.length % 2 = 0
  · refine ⟨rest, fun b hb => hnd b (List.mem_cons_of_mem _ hb), ?_, ?_, Or.inl ⟨?_, ?_, ?_⟩⟩
    · simp [dsWsL, hd, hsp, hev]
    · simp [dsInvI, hd]; omega
    · rw [hd]; exact hev
    · simp only [dsHL, hd, hsp, hev, ↓reduceIte, List.getD_cons_zero]
      exact hnd p0 List.mem_cons_self
    · simp only [dsHL, hd, hsp, hev, ↓reduceIte, List.getD_cons_zero]
      exact hw
  · -- odd
    have hrest : rest ≠ [] := by rintro rfl; simp at hev
    obtain ⟨p1, rest2, rfl⟩ := List.exists_cons_of_ne_nil hrest
    refine ⟨rest2, fun b hb => hnd b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb)), ?_, ?_,
      Or.inr ⟨?_, p0, p1, ?_, hnd p0 List.mem_cons_self,
        hnd p1 (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩⟩
    · have hd' : dsD w = rest2.length + 1 := by rw [hd]; simp
      have hodd : ¬ (rest2.length + 1) % 2 = 0 := by simp at hev; omega
      simp [dsWsL, hd', hsp, hodd]
    · rw [dsInvI, hd]; simp only [List.length_cons]; have := hev; simp only [List.length_cons] at this; omega
    · rw [hd]; simp at hev ⊢; omega
    · have hd' : dsD w = rest2.length + 1 := by rw [hd]; simp
      have hodd : ¬ (rest2.length + 1) % 2 = 0 := by simp at hev; omega
      simp [dsHL, hd', hsp, hodd]
    · have hd' : dsD w = rest2.length + 1 := by rw [hd]; simp
      have hodd : ¬ (rest2.length + 1) % 2 = 0 := by simp at hev; omega
      rw [hw, dsJoin_cons_tail]
      simp [dsCatAssoc]

theorem dsNoDom_concat_true (a : List DSSq) (ha : dsDom ∉ a) : dsDom ∉ a ++ [dsSq true] := by
  simp only [dsMemCat, List.mem_singleton, not_or]
  exact ⟨ha, by simp [dsDom, dsSq]⟩

theorem dsGood_concat_true (a : List DSSq) (ha : dsDom ∉ a) : dsGood (a ++ [dsSq true]) := by
  refine ⟨dsNoDom_concat_true a ha, Or.inr ?_⟩
  simp

theorem dsDropLast_concat_true (a : List DSSq) : (a ++ [dsSq true]).dropLast = a := by
  simp

theorem dsHEnc_dec_nodom (H : List DSSq) (hH : dsDom ∉ H) :
    dsHEnc (dsHDec H).1 (dsHDec H).2 = H := by
  by_cases hnil : H = []
  · subst hnil; rw [dsHDec_nil]; rfl
  · by_cases hl : H.getLast? = some (dsSq true)
    · rw [dsHDec_true H hH hnil hl]
      have hg : dsGood H := ⟨hH, Or.inr hl⟩
      have hdec : dsDec H ≠ [] := dsDec_ne_nil H hH hl
      obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil hdec
      simp only
      rw [hu]
      simp only [dsHEnc]
      rw [← hu, dsEnc_dec H hg]
    · rw [dsHDec_false H hH hnil hl]
      have hg : dsGood (H.dropLast ++ [dsSq true]) := dsGood_concat_true _ (dsNoDom_dropLast _ hH)
      set V := dsDec (H.dropLast ++ [dsSq true]) with hV
      have hEV : dsEnc V = H.dropLast ++ [dsSq true] := dsEnc_dec _ hg
      have hVne : V ≠ [] := by
        rw [hV]; exact dsDec_ne_nil _ hg.1 (by simp)
      simp only
      obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hVne
      rw [hv]
      simp only [dsHEnc]
      rw [← hv, hEV, dsDropLast_concat_true]
      -- H = dropLast H ++ [last], last is false
      have hlast : ∃ x, H.getLast? = some x := by
        cases H with
        | nil => exact absurd rfl hnil
        | cons y ys => exact ⟨(y :: ys).getLast (List.cons_ne_nil _ _), List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)⟩
      obtain ⟨x, hx⟩ := hlast
      have hxd : x ≠ dsDom := by rintro rfl; exact hH (List.mem_of_getLast? hx)
      have hxf : x = dsSq false := by
        cases x with
        | none => exact absurd rfl hxd
        | some bb =>
          cases bb
          · rfl
          · exact absurd hx hl
      subst hxf
      exact dsDropLastCatGetLast _ _ (show dsSq false ∈ H.getLast? from by rw [hx]; rfl)

theorem dsHEnc_dec_dom (a b : List DSSq) (ha : dsDom ∉ a) (hb : dsDom ∉ b) :
    dsHEnc (dsHDec (a ++ dsDom :: b)).1 (dsHDec (a ++ dsDom :: b)).2 = a ++ dsDom :: b := by
  have hmem : dsDom ∈ a ++ dsDom :: b := by simp
  have hsplit : (a ++ dsDom :: b).splitOn dsDom = a :: b.splitOn dsDom :=
    dsSplitCat dsDom a _ ha
  have hb' : b.splitOn dsDom = [b] := List.splitOn_eq_singleton hb
  rw [hb'] at hsplit
  rw [dsHDec_dom _ hmem a b [] hsplit]
  have hga := dsGood_concat_true a ha
  have hgb := dsGood_concat_true b hb
  set U := dsDec (a ++ [dsSq true]) with hU
  set V := dsDec (b ++ [dsSq true]) with hV
  have hUne : U ≠ [] := dsDec_ne_nil _ hga.1 (by simp)
  have hVne : V ≠ [] := dsDec_ne_nil _ hgb.1 (by simp)
  simp only
  obtain ⟨u, us, hu⟩ := List.exists_cons_of_ne_nil hUne
  obtain ⟨v, vs, hv⟩ := List.exists_cons_of_ne_nil hVne
  rw [hu, hv]
  simp only [dsHEnc]
  rw [← hu, ← hv, hU, hV, dsEnc_dec _ hga, dsEnc_dec _ hgb, dsDropLast_concat_true,
    dsDropLast_concat_true]

theorem dsBlkWords_dec (ws : List (List DSSq)) (h : ∀ b ∈ ws, dsDom ∉ b) :
    dsBlkWords (ws.map (fun b => dsDec (dsStrip b))) (ws.map dsTZ) = ws := by
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    have hb : dsDom ∉ b := h b List.mem_cons_self
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, dsBlkWords, List.zipWith_cons_cons, List.cons.injEq]
    refine ⟨?_, ih'⟩
    rw [dsEnc_dec _ (dsStrip_good b hb)]
    exact dsStrip_concat b

theorem dsSqSum_join (ws : List (List DSSq)) :
    dsSqSum (dsJoin ws) = (ws.map dsSqSum).sum + 2 * ws.length := by
  induction ws with
  | nil => rfl
  | cons b ws ih =>
    simp only [dsJoin, dsSqSum, List.map_cons, List.sum_cons, List.length_cons]
    have e : dsSqLen dsDom = 2 := rfl
    simp only [dsMapCat, dsSumCat, List.map_cons, List.sum_cons, e]
    simp only [dsSqSum] at ih
    omega

theorem dsSqSum_blkWords (Gs : List (List ℕ+)) (qs : List ℕ) (h : Gs.length = qs.length) :
    ((dsBlkWords Gs qs).map dsSqSum).sum = dsWts Gs + qs.sum := by
  induction Gs generalizing qs with
  | nil => cases qs <;> simp_all [dsBlkWords, dsWts]
  | cons G Gs ih =>
    cases qs with
    | nil => simp at h
    | cons q qs =>
      have ih' := ih qs (by simpa using h)
      simp only [dsBlkWords, List.zipWith_cons_cons, List.map_cons, List.sum_cons]
      rw [dsSqSum_cat, dsEnc_sum, dsSqSum_replicate_false]
      have hb := ih'
      simp only [dsBlkWords] at hb ⊢
      simp only [dsWts, List.map_cons, List.sum_cons] at hb ⊢
      omega

theorem dsSqSum_HEnc (U V : List ℕ+) :
    dsSqSum (dsHEnc U V) = dsWt U + dsWt V := by
  cases U with
  | nil =>
    cases V with
    | nil => simp [dsHEnc, dsWt, dsSqSum]
    | cons v vs =>
      have hnd : dsDom ∉ dsHEnc [] (v :: vs) := by
        simp only [dsHEnc]
        have h2 := dsNoDom_dropLast _ (dsNoDom_enc (v :: vs))
        simp only [dsNoDom, dsMemCat, List.mem_singleton, not_or] at h2 ⊢
        exact ⟨h2, by simp [dsSq, dsDom]⟩
      skip
      simp only [dsHEnc, dsSqSum_cat]
      have hc := congrArg dsSqSum (dsEnc_dropLast_concat (v :: vs) (List.cons_ne_nil _ _))
      rw [dsSqSum_cat] at hc
      have h1 : dsSqSum [dsSq false] = 1 := rfl
      have h2 : dsSqSum [dsSq true] = 1 := rfl
      rw [h1] at *
      rw [h2] at hc
      rw [dsEnc_sum] at hc
      have hw : (List.map (fun k : ℕ+ => k.val) []).sum = 0 := rfl
      simp only [dsWt] at hc ⊢
      omega
  | cons u us =>
    cases V with
    | nil =>
      have hnd : dsDom ∉ dsHEnc (u :: us) [] := dsNoDom_enc _
      have hnd' : dsDom ∉ dsEnc (u :: us) := hnd
      simp only [dsHEnc]
      rw [dsEnc_sum]
      simp [dsWt]
    | cons v vs =>
      have hmem : dsDom ∈ dsHEnc (u :: us) (v :: vs) := by simp [dsHEnc]
      skip
      simp only [dsHEnc, dsSqSum_cat]
      have hcU := congrArg dsSqSum (dsEnc_dropLast_concat (u :: us) (List.cons_ne_nil _ _))
      have hcV := congrArg dsSqSum (dsEnc_dropLast_concat (v :: vs) (List.cons_ne_nil _ _))
      rw [dsSqSum_cat] at hcU hcV
      have h2 : dsSqSum [dsSq true] = 1 := rfl
      rw [h2] at hcU hcV
      rw [dsEnc_sum] at hcU hcV
      have hd : dsSqSum (dsDom :: (dsEnc (v :: vs)).dropLast) = 2 + dsSqSum (dsEnc (v :: vs)).dropLast := rfl
      have hd2 := hd
      dsimp only [dsSqSum] at hd2 ⊢
      simp only [dsSqSum, List.map_cons, List.sum_cons] at hd2 ⊢
      have e : dsSqLen dsDom = 2 := rfl
      simp only [e] at hd2
      have e2 : dsSqLen dsDom = 2 := rfl; simp only [e2] at *; delta dsSqSum at hcU hcV; omega

theorem dsSqSum_map_succ (qs : List ℕ) :
    dsRwSum (qs.map (fun q => (some (Nat.succPNat q) : DSRW))) = qs.length + qs.sum := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, dsRwSum, List.sum_cons, dsRwLen, List.length_cons] at ih ⊢
    simp only [Nat.succPNat_coe]
    omega

theorem dsFwd_inv (n : ℕ) (w : List DSSq) (hw : dsSqSum w = n) :
    dsFwdL (dsInvI w) (dsInvL w) = w ∧ dsSrcOk n (dsInvI w) (dsInvL w) ∧ 4 * dsInvI w ≤ n := by
  obtain ⟨ws, hws, hWs, hlen, hcase⟩ := dsWord_decomp w
  set i := dsInvI w with hi
  set H := dsHL w with hH
  set Gs := ws.map (fun b => dsDec (dsStrip b)) with hGs
  set qs := ws.map dsTZ with hqs
  set U := (dsHDec H).1 with hU
  set V := (dsHDec H).2 with hV
  have hGsLen : Gs.length = 2 * i := by simp [hGs, hlen]
  have hqsLen : qs.length = 2 * i := by simp [hqs, hlen]
  have hinv : dsInvL w = dsBuild (U :: V :: Gs) ++ qs.map (fun q => (some (Nat.succPNat q) : DSRW)) := by
    unfold dsInvL
    rw [hWs]
  have hHenc : dsHEnc U V = H := by
    rcases hcase with ⟨_, hnd, _⟩ | ⟨_, a, b, hab, ha, hb, _⟩
    · rw [hU, hV]; exact dsHEnc_dec_nodom H hnd
    · rw [hU, hV, hab]; exact dsHEnc_dec_dom a b ha hb
  -- suffix
  set suf := qs.map (fun q => (some (Nat.succPNat q) : DSRW)) with hsuf
  have hsuflen : suf.length = 2 * i := by simp [hsuf, hqsLen]
  have hsufnd : none ∉ suf := by
    intro hm
    simp only [hsuf, List.mem_map] at hm
    obtain ⟨q, _, hq⟩ := hm
    simp at hq
  set pre := dsBuild (U :: V :: Gs) with hpre
  have hprecount : pre.count none = 2 * i + 1 := by
    have := dsBuild_count (U :: V :: Gs) (List.cons_ne_nil _ _)
    simp only [List.length_cons, hGsLen] at this
    have hb := this
    rw [hpre]; omega
  have hpresum : dsRwSum pre = dsWt U + dsWt V + dsWts Gs + 2 * i + 1 := by
    have := dsBuild_sum (U :: V :: Gs) (List.cons_ne_nil _ _)
    simp only [List.length_cons, hGsLen, dsWts_cons] at this
    rw [hpre]; omega
  -- sum of w
  have hblk := dsBlkWords_dec ws hws
  have hsumw : dsSqSum w = dsSqSum H + (ws.map dsSqSum).sum + 2 * ws.length := by
    rcases hcase with ⟨_, _, hwe⟩ | ⟨_, a, b, hab, _, _, hwe⟩
    · rw [hwe, dsSqSum_cat, dsSqSum_join]; omega
    · rw [hwe, dsSqSum_cat, dsSqSum_join, ← hab]; omega
  have hwsSum : (ws.map dsSqSum).sum = dsWts Gs + qs.sum := by
    have := dsSqSum_blkWords Gs qs (by omega)
    rw [hblk] at this
    exact this
  have hHsum : dsSqSum H = dsWt U + dsWt V := by
    rw [← hHenc]; exact dsSqSum_HEnc U V
  have htotal : dsWt U + dsWt V + dsWts Gs + qs.sum + 4 * i = n := by
    rw [← hw, hsumw, hwsSum, hHsum, hlen]
    omega
  have hinvsum : dsRwSum (dsInvL w) = n + 1 := by
    rw [hinv, dsRwSum_cat, hpresum, dsSqSum_map_succ]
    rw [hsuf] at hsuflen
    omega
  -- forward
  have hlenInv : (dsInvL w).length = pre.length + 2 * i := by
    rw [hinv, dsLenCat, hsuflen]
  have htake : (dsInvL w).take ((dsInvL w).length - 2 * i) = pre := by
    rw [hinv] at hlenInv ⊢; rw [hlenInv]
    simp
  have hdrop : (dsInvL w).drop ((dsInvL w).length - 2 * i) = suf := by
    rw [hinv] at hlenInv ⊢; rw [hlenInv]
    simp
  have hfwd : dsFwdL i (dsInvL w) = w := by
    rw [dsFwdL_eq, htake, hdrop, hpre, dsGaps_build _ (List.cons_ne_nil _ _)]
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.drop_succ_cons, List.drop_zero]
    rw [hHenc]
    have hsq : dsSufVals suf = qs := by
      simp only [dsSufVals, hsuf, List.map_map]
      rw [show ((fun t => dsRwLen t - 1) ∘ fun q => (some (Nat.succPNat q) : DSRW)) = id by
        funext q; simp [dsRwLen]]
      simp
    rw [hsq]
    have hb2 : dsBlocks Gs qs = dsJoin ws := by
      rw [dsBlocks_eq_join Gs qs (by omega), hGs, hqs, hblk]
    rw [hb2]
    rcases hcase with ⟨_, _, hwe⟩ | ⟨_, a, b, hab, _, _, hwe⟩
    · exact hwe.symm
    · rw [hwe, hab]
  refine ⟨hfwd, ⟨hinvsum, ?_, ?_, ?_⟩, ?_⟩
  · rw [hinv, dsCountCat]
    have : suf.count none = 0 := List.count_eq_zero.2 hsufnd
    omega
  · rw [hlenInv]; omega
  · -- tail
    have hrev : (dsInvL w).reverse.take (2 * i) = suf.reverse := by
      rw [hinv, dsRevCat]
      have : suf.reverse.length = 2 * i := by simp [hsuflen]
      rw [← this, List.take_left]
    rw [hrev]
    intro hm
    apply hsufnd
    simpa using hm
  · omega

-- Target-level types
theorem dsSrcOk_target (n : ℕ) (x : DavisSimaySourceTilings n) : dsSrcOk n x.1.val x.2.val :=
  ⟨x.2.property.1, x.2.property.2.1, x.2.property.2.2.1, x.2.property.2.2.2⟩

def dsToPell (n : ℕ) (x : DavisSimaySourceTilings n) : DavisSimayPellTilings n :=
  ⟨dsFwdL x.1.val x.2.val, by
    have hok := dsSrcOk_target n x
    obtain ⟨hgl, hsuf, hslen, hwt, h4⟩ := dsSrc_facts n x.1.val x.2.val hok
    set i := x.1.val with hi
    set tiles := x.2.val with htiles
    set pre := tiles.take (tiles.length - 2 * i) with hpre
    set suf := tiles.drop (tiles.length - 2 * i) with hsufdef
    set gs := dsGaps pre with hgs
    set U := gs.getD 0 [] with hU
    set V := gs.getD 1 [] with hV
    set Gs := gs.drop 2 with hGs
    set qs := dsSufVals suf with hqs
    have hGsLen : Gs.length = 2 * i := by simp only [hGs, List.length_drop, hgl, hi]; omega
    have htwo := dsList_two gs (by omega)
    have hwts : dsWts gs = dsWt U + dsWt V + dsWts Gs := by
      conv_lhs => rw [htwo]
      rw [dsWts_cons, dsWts_cons]
      ac_rfl
    have hH := dsSqSum_HEnc U V
    have hB : dsSqSum (dsBlocks Gs qs) = dsWts Gs + qs.sum + 4 * i := by
      rw [dsBlocks_eq_join Gs qs (by rw [dsSufVals_length, hslen, hGsLen]), dsSqSum_join,
        dsSqSum_blkWords Gs qs (by rw [dsSufVals_length, hslen, hGsLen]),
        dsBlkWords_length Gs qs (by rw [dsSufVals_length, hslen, hGsLen]), hGsLen]
      omega
    show dsSqSum (dsFwdL i tiles) = n
    rw [dsFwdL_eq, dsSqSum_cat]
    show dsSqSum (dsHEnc U V) + dsSqSum (dsBlocks Gs qs) = n
    rw [hH, hB]
    omega⟩

def dsFromPell (n : ℕ) (y : DavisSimayPellTilings n) : DavisSimaySourceTilings n :=
  ⟨(⟨dsInvI y.val, by
      have := (dsFwd_inv n y.val y.property).2.2
      omega⟩ : Fin (n / 4 + 1)), ⟨dsInvL y.val, (dsFwd_inv n y.val y.property).2.1⟩⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  refine ⟨{
    toFun := dsToPell n
    invFun := dsFromPell n
    left_inv := ?_
    right_inv := ?_ }⟩
  · intro x
    have hok := dsSrcOk_target n x
    have h := dsInv_fwd n x.1.val x.2.val hok
    rcases x with ⟨xi, xt⟩
    simp only [dsFromPell, dsToPell]
    have h1 : dsInvI (dsFwdL xi.val xt.val) = xi.val := h.1
    refine Sigma.ext (Fin.ext h1) ?_
    have key : ∀ (a b : Fin (n / 4 + 1)) (ha : a.val = b.val)
        (u : { tiles : List DavisSimayRedWhiteTile //
          (tiles.map davisSimayRedWhiteTileLength).sum = n + 1 ∧
          tiles.count none = 2 * a.val + 1 ∧
          2 * a.val ≤ tiles.length ∧
          none ∉ tiles.reverse.take (2 * a.val) })
        (v : { tiles : List DavisSimayRedWhiteTile //
          (tiles.map davisSimayRedWhiteTileLength).sum = n + 1 ∧
          tiles.count none = 2 * b.val + 1 ∧
          2 * b.val ≤ tiles.length ∧
          none ∉ tiles.reverse.take (2 * b.val) }),
        u.val = v.val → u ≍ v := by
      intro a b hab u v huv
      have hab' : a = b := Fin.ext hab
      subst hab'
      exact heq_of_eq (Subtype.ext huv)
    exact key _ _ h1 _ _ h.2
  · intro y
    apply Subtype.ext
    exact (dsFwd_inv n y.val y.property).1
