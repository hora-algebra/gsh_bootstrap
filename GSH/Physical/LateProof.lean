module

public import GSH.Physical.Sleeve

@[expose] public section

/-!
Exact agreement over displaced late bands, including the relative
position of every raw state used by a comparison selector.
-/
set_option autoImplicit false
namespace GSH.Physical
open GSH.Scan GSH.Avoider
open GSH.High (Track Family Markers Line cut Aligned EqualCaps block)
open GSH.Mix.Period

variable {A M V : Type} {n k i j : Nat} {τ u v x y o t r : Int}
    {F : High.Frame n τ k} {Z : Markers A F} {f h g : Line A} {w b : Path}
    {s : Family n} {c : Word A}

theorem raw (late : s.late=true) (hx : F.band s x) (hy : F.band s y)
    (src : Track Z f t w) (test : Track Z h u b)
    (go : x≤(w (s.h.val+1)).raw) (post : y≤(b (s.h.val+1)).raw)
    (caps : EqualCaps F s.h.val t u x y) (same : Aligned f h x y 0 (30*F.N)) :
    ∀ i, s.h.val≤i → i<n → (w (i+1)).raw+(y-x)=(b (i+1)).raw := by
  intro i lo hi
  induction i with
  | zero =>
    have first := GSH.Late.opening late hx hy src test go post caps same
    rwa [show s.h.val=0 by omega] at first
  | succ i ih =>
    by_cases e : s.h.val=i+1
    · have first := GSH.Late.opening late hx hy src test go post caps same
      rwa [e] at first
    · exact (GSH.Late.tomorrow hx src test caps same (by omega) hi (ih (by omega) (by omega))).1

theorem move_caps (caps : EqualCaps F j t u x y) (o : Int) :
    EqualCaps F j t u (x-o) (y-o) := by
  intro i hi lo
  have := caps i hi lo
  omega

open GSH.Late (Data inherited band sleeve_exists records above use agree)
open GSH.Mix.Phases (product)
variable {m : Nat}

theorem displaceLate (T : Action A M V) (small : GSH.Mix.Small (fun _ : M => True) m)
    {H : High.Frame n (product m) k} (Z : Markers A H) :
    Nonempty (Late T Z (Data n M)) := by
  refine ⟨checked T Z,?_⟩
  intro j f t w late actual early far
  have period : High.Pure H j f := fun _ => band actual j.h.isLt far
  obtain ⟨c,pq,short,all⟩ := sleeve_exists late period
  obtain ⟨d,sameD⟩ := records T small late actual far period
  refine ⟨c,d,short,?_⟩
  intro o x bx
  have hx := bx.2.2.2.1
  have go := above late hx far
  have eq := sameD _ hx
  have check := use T late hx actual early go pq (all _ hx) eq
  refine ⟨⟨f,x,bx,rfl,all _ hx,check⟩,?_⟩
  intro g u y b r by' trial test caps same minR maxR
  have hy := by'.2.2.2.1
  obtain ⟨h,known,sl,pass⟩ := restore by' test
  have aligned := reconstruct by' pq (all _ hx) sl known same
  obtain ⟨post,recorded⟩ := pass g _ u b hy trial rfl (inherited (all _ hx) aligned)
  have caps' := move_caps caps o
  have ok := raw late hx hy actual trial go post caps' aligned
  rw [show y-o-(x-o)=y-x by omega] at ok
  have := bx.2.1
  have := bx.2.2.1
  have := H.level (i:=j.h.val+1) j.h.isLt
  have := RowBounds.low_room H j
  have e := agree T late hx hy actual trial go post caps' aligned (eq.trans recorded.symm)
    (r:=r+o) (by omega) (by omega)
  rw [show x-o+(r+o)=x+r by omega,show y-o+(r+o)=y+r by omega] at e
  exact ⟨e.1,e.2,ok⟩

theorem hasLate {A M V : Type} (T : Avoider.Action A M V) (n : Nat) (l : List M)
    (all : ∀ x, x∈l) : HasLate T n l.length := by
  refine ⟨GSH.Late.Data n M,⟨fun _ => (T.unit,false)⟩,GSH.Late.listed ⟨l,all⟩ n,?_⟩
  intro k F Z
  exact displaceLate T ⟨l,Nat.le_refl _,fun x _ => all x⟩ Z

end GSH.Physical
