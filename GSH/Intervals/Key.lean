module

public import GSH.Intervals.Stable
public import GSH.Activity.Displacements

@[expose] public section

/-! Bounded data for one possible source of an arithmetic
test. The actual number of copies is absent. The two signed
offsets are relative to the launch site and to the break. -/
set_option autoImplicit false
namespace GSH.Intervals
open Mixed Mixed.Cold Mixed.Geom Mixed.Geom.Tape Avoider Recall
open scoped Classical
noncomputable section
variable {A M Y : Type} {d i j u v z n : Nat}
    {a b c t t' l r : Tape A M Y d}
variable {L : Nat} {B B' : Basis A M Y d} {f f' : Frame A M Y d}
variable {area b₀ q : Nat}

structure Key (A M Y : Type) (d area b₀ : Nat) where
  basis : Basis A M Y d
  left : Fin (area+b₀+10*d+1)
  right : Fin (30*d+1)

namespace Key

theorem listed (ha : Listed A) (hm : Listed M) (hy : Listed Y) :
    Listed (Key A M Y d area b₀) := by
  apply Stages.listed_inj ((Basis.listed d ha hm hy).prod
    ((Listed.fin (area+b₀+10*d+1)).prod (Listed.fin (30*d+1))))
      (fun k => (k.basis,k.left,k.right))
  rintro ⟨a,b,c⟩ ⟨u,v,w⟩ e
  simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl,rfl⟩ := e; rfl

variable (k : Key A M Y d area b₀)

def x := (k.left.val:Int)-area
def y := (k.right.val:Int)-10*d

def output : Y × Int :=
  (k.basis.val.payload,k.x-k.basis.val.startTrim.val-k.y-k.basis.val.endTrim.val)

def fits (L q : Nat) (t : Tape A M Y d) (i j : Nat) :=
  i+b₀+20*d<j ∧ k.basis.val.q.val=q ∧
    ∃ u v : Nat, u=i+k.x ∧ v=j+k.y ∧ Piece L t u v k.basis

theorem bounds : -(area:Int)≤k.x ∧ k.x≤b₀+10*(d:Int) ∧ -10*(d:Int)≤k.y ∧ k.y≤20*(d:Int) := by
  unfold x y;omega

theorem regular (L q : Nat) : Arc (k.fits L q) := by
  have p := ((Piece.recognize L k.basis).endOffset k.y).displaced k.x
  apply ((Arc.limit (b₀+20*d+1)).two p (fun l e => l ∧ k.basis.val.q.val=q ∧ e)).iff
  intro t i j _ _
  constructor
  · rintro ⟨lo,g,u,x,_,v,y,_,_,a⟩;exact ⟨by omega,g,u,v,x,y,a⟩
  rintro ⟨lo,g,u,v,x,y,a⟩
  have := k.bounds
  exact ⟨by omega,g,u,x,by omega,v,y,Nat.le_of_lt a.1,a.inside,a⟩

end Key
end
end GSH.Intervals
