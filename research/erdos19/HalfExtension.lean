import HalfRanks
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace E19Half

abbrev V := Fin 12
abbrev P := V × V
abbrev Color := Fin 23

/-- Each LU line has exactly one outside pair, written in increasing order. -/
def lu : Finset P := Finset.univ.filter (fun p => p.1 < p.2)

def atRow (x : V) : Finset P := lu.filter fun p =>
  ((pairs.drop (2*x.val)).take 2).contains (p.1.val, p.2.val)

def atCol (y : V) : Finset P := lu.filter fun p => p.1 = y ∨ p.2 = y

def available (I : Finset P) (cU : P → Color) (x y : V) : Finset Color :=
  Finset.univ \ (((atRow x \ I).image cU) ∪ ((atCol y \ I).image cU))

private theorem row_counts : ∀ x : V, (atRow x).card = if x.val < 9 then 2 else 0 := by
  decide

private theorem col_counts : ∀ y : V, (atCol y).card = 11 := by decide

/-- It suffices for I to cover every low column. Further admissibility conditions
on the matching I and properness of the old coloring can only restrict the inputs. -/
def CoversLow (I : Finset P) : Prop :=
  ∀ y : V, y.val < 5 → ∃ p ∈ atCol y, p ∈ I

theorem available_lower (I : Finset P) (hI : CoversLow I)
    (cU : P → Color) (x y : V) :
    lower x.val y.val ≤ (available I cU x y).card := by
  have hx := Finset.card_le_card (Finset.sdiff_subset (s := atRow x) (t := I))
  rw [row_counts] at hx
  have hy : (atCol y \ I).card ≤ if y.val < 5 then 10 else 11 := by
    split_ifs with h
    · obtain ⟨p, hp, hpI⟩ := hI y h
      have hlt : atCol y \ I ⊂ atCol y := by
        refine Finset.ssubset_iff_of_subset (Finset.sdiff_subset) |>.2 ?_
        exact ⟨p, hp, fun hh => (Finset.mem_sdiff.mp hh).2 hpI⟩
      have := Finset.card_lt_card hlt
      rw [col_counts] at this
      omega
    · exact (Finset.card_le_card Finset.sdiff_subset).trans (col_counts y).le
  have h1 := Finset.card_image_le (s := atRow x \ I) (f := cU)
  have h2 := Finset.card_image_le (s := atCol y \ I) (f := cU)
  have hu := Finset.card_union_le ((atRow x \ I).image cU) ((atCol y \ I).image cU)
  have hd := Finset.le_card_sdiff
    (((atRow x \ I).image cU) ∪ ((atCol y \ I).image cU)) (Finset.univ : Finset Color)
  change _ ≤ (Finset.univ \ _).card
  simp only [Finset.card_univ, Fintype.card_fin] at hd
  unfold lower
  omega

abbrev Edge := {p : P // cross p.1.val p.2.val = true}
def rowRank (e : Edge) := rows[e.val.1.val]!.idxOf e.val.2.val
def colRank (e : Edge) := cols[e.val.2.val]!.idxOf e.val.1.val

def ProperOnEdges (g : Edge → Color) : Prop := ∀ e f, e ≠ f →
  (e.val.1 = f.val.1 ∨ e.val.2 = f.val.2) → g e ≠ g f

/-- Smaller rank is preferred at both ends. This is the only list-coloring
interface used below; rowRank and colRank are fixed explicit strict orders. -/
def RankedListColoring : Prop := ∀ l : Edge → Finset Color,
    (∀ e, rowRank e + colRank e < (l e).card) →
    ∃ g : Edge → Color, ProperOnEdges g ∧ ∀ e, g e ∈ l e

private theorem rank_bounds :
    ∀ x y : V, cross x.val y.val = true →
      rows[x.val]!.idxOf y.val + cols[y.val]!.idxOf x.val < lower x.val y.val := by
  decide

theorem extend_cU_of_ranked (hkernel : RankedListColoring)
    (I : Finset P) (hI : CoversLow I) (cU : P → Color) :
    ∃ g : Edge → Color, ProperOnEdges g ∧
      ∀ e, g e ∈ available I cU e.val.1 e.val.2 := by
  apply hkernel
  intro e
  exact (rank_bounds _ _ e.property).trans_le (available_lower I hI cU _ _)

#print axioms extend_cU_of_ranked
end E19Half
