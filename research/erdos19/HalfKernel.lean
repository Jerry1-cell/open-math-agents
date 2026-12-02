import HalfExtension
import RankList

namespace E19Half

def left (e : Edge) := e.val.1
def right (e : Edge) := e.val.2
private theorem rows_strict (e f : Edge) (hs : left e = left f)
    (hr : rowRank e = rowRank f) : e = f := by
  have aux : ∀ x y z : V, cross x y = true → cross x z = true →
      rows[x.val]!.idxOf y.val = rows[x.val]!.idxOf z.val → y = z := by decide
  obtain ⟨⟨x,y⟩,h⟩ := e
  obtain ⟨⟨x',z⟩,h'⟩ := f
  change x = x' at hs
  subst x'
  exact Subtype.ext (Prod.ext rfl (aux x y z h h' hr))

private theorem cols_strict (e f : Edge) (hs : right e = right f)
    (hr : colRank e = colRank f) : e = f := by
  have aux : ∀ x z y : V, cross x y = true → cross z y = true →
      cols[y.val]!.idxOf x.val = cols[y.val]!.idxOf z.val → x = z := by decide
  obtain ⟨⟨x,y⟩,h⟩ := e
  obtain ⟨⟨z,y'⟩,h'⟩ := f
  change y = y' at hs
  subst y'
  exact Subtype.ext (Prod.ext (aux x z y h h' hr) rfl)


theorem extend_cU (I : Finset P) (hI : CoversLow I) (cU : P → Color) :
    ∃ g : Edge → Color, ProperOnEdges g ∧
      ∀ e, g e ∈ available I cU e.val.1 e.val.2 := by
  apply extend_cU_of_ranked _ I hI cU
  intro lists bounds
  obtain ⟨g,hm,hp⟩ := E19Rank.rank_sum_list_coloring Finset.univ left right rowRank colRank
    rows_strict cols_strict lists (fun e _ => bounds e)
  exact ⟨g,fun e f hne ha => hp e (Finset.mem_univ _) f (Finset.mem_univ _) hne ha,
    fun e => hm e (Finset.mem_univ _)⟩

#print axioms extend_cU
end E19Half
