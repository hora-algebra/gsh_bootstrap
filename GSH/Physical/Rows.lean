module

public import GSH.WideRows.Extras
public import GSH.Physical.LateProof

@[expose] public section

set_option autoImplicit false
namespace GSH.Physical
open GSH.Scan GSH.Avoider
open GSH.High (Track Family Markers Line cut Aligned EqualCaps block)
open GSH.Mix.Period

variable {A M V : Type} {n k i j : Nat} {τ u v x y o t r : Int}
    {F : High.Frame n τ k} {Z : Markers A F} {f h g : Line A} {w b : Path}
    {s : Family n} {c : Word A}
variable {D : Int} {T : Action A M V} {q : Family n}
open GSH.High (Piece shift)
open GSH.WideRows (May limit)

theorem Band.plain (h : Band F s o x) (early : s.late=false) : F.band s x := by
  have a := h.2.2.2.1
  rwa [h.1 early,Int.sub_zero] at a

theorem Band.source (h : Band F s o x) : WideRows.Source F s x :=
  ⟨(nonnegative h).2,h.2.2.2.2,h.plain⟩

theorem Band.cut_in (h : Band F s o x) :
    0≤x ∧ x<F.N ∧ (F.lev s.h.val).M < x := by
  have := F.cut_in h.2.2.2.1
  have := F.level (i:=s.h.val+1) s.h.isLt
  have := h.2.1
  have := h.2.2.2.2
  omega

theorem realized (T : Action A M V) (band : Band F s o x)
    (actual : Track Z f t w) (near : Near F.N D x y t)
    (align : Same 0 (30*F.N) (shift f x) h) :
    May T Z D s h y (High.piece T s f w) := by
  obtain ⟨d,e,a,b,c,l,eq⟩ := near
  exact ⟨x,t,D*d+e,f,w,band.source,⟨d,e,a,b,c,l,rfl⟩,
    by rw [eq,Int.emod_emod_of_dvd _ F.div],actual,align,rfl⟩

def Together (T : Action A M V) (Z : Markers A F) (D : Int)
    (j : Family n) (o : Int) (f : Line A) (t : Int) (s : Family n) (r : Piece M s) :=
  ∃ x, Band F j o x ∧ May T Z D s (shift f x) (t-x) r

theorem rows (T : Action A M V) (Z : Markers A F) (D : Int)
    (l : List (M × Bool)) (all : ∀ x, x∈l) (q : Family n) (o : Int)
    (actual : Track Z f t w)
    (far : q.late=true → (F.lev (q.h.val+1)).B≤3*(w (q.h.val+1)).raw)
    (s : Family n) : Small (limit l.length) (Together T Z D q o f t s) := by
  by_cases yes : ∃ x, Band F q o x
  · obtain ⟨x,p⟩ := yes
    have hp : High.Pure F q (shift f o) :=
      fun late => WideRows.purity actual late (far late) p.2.1 p.2.2.1 late
    apply (WideRows.bounded (Z:=Z) (T:=T) (s:=s) (t:=t-o) (D:=D) l all hp).smaller
    rintro r ⟨a,h,p⟩
    refine ⟨a-o,h.2.2.2.1,?_⟩
    rw [show t-o-(a-o)=t-a by omega,show shift (shift f o) (a-o)=shift f a by
      funext i;unfold shift;congr 1;omega]
    exact p
  · exact Small.empty fun _ ⟨x,h,_⟩ => yes ⟨x,h⟩

end GSH.Physical
