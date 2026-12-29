module

public import GSH.Ledger.Foreign

@[expose] public section

/-!
Simultaneous coverage of an arbitrary signed total by each
requested copy and data value, before the optional vetoes.
-/
set_option autoImplicit false
namespace GSH.Ledger
open Stages LowPulse Reservoir Pack
variable {k c : Nat} {δ : Int} {E U : Fin 2 → Type} {D : Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : LowPulse.Keys a H G C}
    {r : Payload a U}

noncomputable section
open Classical
namespace Layout
variable (L : Layout p r)
    {x y z : L.Piece} {t u : a.T} {f : Form} {w v i j : Int}

def Request (w : Int) (i : Fin 2) (e : E i) (b : U i) (j : Fin c)
    (t : (a.P i).T) (x y : L.Piece) :=
  (a.R.label i t).1=e ∧ (r.data ⟨i,t⟩).1=b ∧ a.R.copy i t=j ∧
  L.Left ⟨i,t⟩ x ∧ L.Right ⟨i,t⟩ y ∧ L.encode x+L.encode y=w

theorem make (z : L.Piece) (g : L.Good z) (legal : (L.form z).Legal L.sizes)
    (i : Fin 2) (e : E i) (b : U i) (j : Fin c) :
    ∃ t : (a.P i).T, ∃ x y, L.Request (L.encode z) i e b j t x y := by
  obtain ⟨t,x,y,u,v,el,d,cp,l,h,f,m⟩ :=
    r.covered p L.choose z.main z.aux g.1 g.2 i e b j
  let t' : a.T := ⟨i,t⟩
  let h₁ : L.Piece := ⟨x,u,L.marker t',L.pad t',2⟩
  let h₂ : L.Piece := ⟨y,v,z.addr-L.marker t',z.trunc-L.pad t',z.bias-2⟩
  have left : L.Left t' h₁ := ⟨l,rfl,rfl,rfl⟩
  have k : L.RawR t' h₂ := by
    constructor
    · exact h
    · rw [show L.marker t'+h₂.addr=z.addr by unfold h₂;dsimp;omega]
      exact legal.addr
    · rw [show L.pad t'+h₂.trunc=z.trunc by unfold h₂;dsimp;omega]
      exact legal.trunc
    · rw [show 2+h₂.bias=z.bias by unfold h₂;dsimp;omega]
      exact legal.bias
  have sum : L.add h₁ h₂=z := by
    simp only [add,h₁,h₂,f,m]
    have d (x y : Int) : x+(y-x)=y := by omega
    rw [d,d,d]
  have right : L.Right t' h₂ := (L.accept left k).mpr (by rw [sum]; exact legal)
  exact ⟨t,h₁,h₂,el,d,cp,left,right,by rw [←L.total,sum]⟩

theorem cover (w : Int) (v : Digit L.sizes.order w)
    (i : Fin 2) (e : E i) (b : U i) (j : Fin c) :
    ∃ t : (a.P i).T, ∃ x y, L.Request w i e b j t x y := by
  have h := L.make (L.decode w) (L.decoded w) (L.bounds w) i e b j
  rwa [L.encode_decode,Int.emod_eq_of_lt v.1 v.2] at h

theorem actual (l : L.Left t x) (h : L.Right t y)
    (total : L.encode x+L.encode y=w) :
    L.add x y=L.decode w := by rw [←total,(L.pair l h).2]

end Layout
end
end GSH.Ledger

