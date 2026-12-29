module

public import GSH.LowPulse.Permit

@[expose] public section

/-! Four requests verify both extreme bits at both stages. -/
set_option autoImplicit false
namespace GSH.LowPulse
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : Keys a H G C}

noncomputable section
open Classical Stages
namespace Ready
variable (a : Ready E D δ k c)
variable {x y z : a.X} {t : a.T} {e : Fin 2 → Extreme} {j : Fin 2}

def blockAt (i : Fin 2) := Block.stage (a.P i)
def allEnds (z : a.X) (i : Fin 2) := (a.blockAt i).edges (block z i)
def blockL (t : a.T) (i : Fin 2) (w : Vec (a.P i).I) :=
  ∃ x, a.R.L t x ∧ block x i=w
def safe (z : a.X) := ∀ i, (a.blockAt i).ok (block z i)

def LL (t : a.T) (e : Fin 2 → Extreme) (x : a.X) :=
  a.R.L t x ∧ ∀ i, Block.sideL (a.blockL t i) (e i) (block x i)

def RR (t : a.T) (e : Fin 2 → Extreme) (y : a.X) :=
  a.R.R t y ∧ ∀ i, (a.blockAt i).sideR (a.blockL t i) (e i) (block y i)

def wanted (z : a.X) (i : Fin 2) (top : Bool) :=
  ((a.blockAt i).pin (block z i) top).map (fun j => Sigma.mk i j : (a.P i).I → Pos a.P)

def requests (z : a.X) := [a.wanted z 0 false,a.wanted z 0 true,
    a.wanted z 1 false,a.wanted z 1 true].filterMap id

theorem short (z : a.X) : (a.requests z).length≤4 := List.length_filterMap_le ..

theorem request {i : Fin 2} {j : (a.P i).I} {w : Bool}
    (u : (a.blockAt i).pin (block z i) w=some j) :
    (⟨i,j⟩ : Pos a.P) ∈ a.requests z := by
  have h : a.wanted z i w=some (⟨i,j⟩ : Pos a.P) := by unfold wanted;rw [u];rfl
  apply List.mem_filterMap.mpr
  refine ⟨a.wanted z i w,?_,h⟩
  have split : i=0 ∨ i=1 := by omega
  rcases split with e|e <;> subst i <;> cases w <;> simp

theorem sane (r : a.R.R t y) (i : Fin 2) {w : Vec (a.P i).I}
    (l : a.blockL t i w) :
    (a.blockAt i).ok (valSum w (block y i)) := by
  obtain ⟨x,p,rfl⟩ := l
  exact fun j => (a.R.agree p r).1 ⟨i,j⟩

theorem reads (l : a.LL t e x) (r : a.RR t e y) :
    a.allEnds (valSum x y)=e := by
  funext i
  exact (a.blockAt i).verified (fun _ v => a.sane r.1 i v)
    ⟨x,l.1,rfl⟩ (l.2 i) (r.2 i)

theorem grant (l : a.R.L t x) (r : a.R.R t y) (f : valSum x y=z)
    (fix : ∀ j∈a.requests z, ∀ x', a.R.L t x' → x' j=x j) :
    a.LL t (a.allEnds z) x ∧ a.RR t (a.allEnds z) y := by
  subst z
  refine ⟨⟨l,fun i => (a.blockAt i).edgesL (fun _ v => a.sane r i v)⟩,r,?_⟩
  intro i
  apply (a.blockAt i).edgesR (L:=a.blockL t i) ⟨x,l,rfl⟩
  rintro w j h _ ⟨x',l',rfl⟩
  exact fix _ (a.request h) x' l'

end Ready
end
end GSH.LowPulse

