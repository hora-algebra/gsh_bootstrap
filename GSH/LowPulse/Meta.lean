module

public import GSH.LowPulse.StageEdges

@[expose] public section

/-!
All selection overhead is a fixed finite set, independent of
the eventual number of concrete tags and of the final clock
width. In particular the lock indices are panel numbers.
-/
set_option autoImplicit false
namespace GSH.LowPulse
open Signals Pack Count
variable {k c : Nat} {δ : Int} {E : Fin 2 → Type} {D : Stages.Demand 2}
    {a : Ready E D δ k c} {H G C : Type} {p : Keys a H G C}

open Stages
abbrev Overhead := (Fin 2 → Extreme) × Extreme × Locks

theorem overhead : Listed Overhead := by
  have b := Multiple.bools
  have t : Listed Extreme := listed_pi b (fun _ => b)
  exact (listed_pi (Listed.fin _) (fun _ => t)).prod
    (t.prod (listed_pi (Listed.fin _) (fun _ => Listed.fin _)))

/-- An arbitrary base auxiliary alphabet can be enlarged by exactly
the above fixed factor. The old alphabet need not be inhabited. -/
structure Payload (a : Ready E D δ k c) (U : Fin 2 → Type) where
  split : ∀ i, D i (past a.P i) → U i × Overhead
  full : ∀ i x, ∃ y, split i y=x

noncomputable section
open Classical
namespace Payload
variable {U : Fin 2 → Type} (r : Payload a U) (p : Keys a H G C)

def data (t : a.T) := r.split t.1 (a.R.aux t.1 t.2)
def profile (t : a.T) := (r.data t).2
def layer (p : Keys a H G C) : Layer p := ⟨fun t => (r.profile t).2.2⟩
def target (z : a.X) (v : (r.layer p).V) : Overhead :=
  (a.allEnds z,(r.layer p).slab.edges v,(r.layer p).code v)

def left (t : a.T) (x : a.X) (u : (r.layer p).V) :=
  a.LL t (r.profile t).1 x ∧ (r.layer p).LL t (r.profile t).2.1 u

def right (t : a.T) (y : a.X) (v : (r.layer p).V) :=
  a.RR t (r.profile t).1 y ∧ (r.layer p).RR t (r.profile t).2.1 v

variable {x y z : a.X} {t : a.T} {u v : (r.layer p).V}

theorem covered (enough : 4≤k)
    (z : a.X) (q : (r.layer p).V) (cz : a.safe z) (cq : (r.layer p).legal q)
    (i : Fin 2) (e : E i) (w : U i) (j : Fin c) :
    ∃ t : (a.P i).T, ∃ x y u v,
      (a.R.label i t).1=e ∧ (r.data ⟨i,t⟩).1=w ∧ a.R.copy i t=j ∧
      r.left p ⟨i,t⟩ x u ∧ r.right p ⟨i,t⟩ y v ∧ valSum x y=z ∧ valSum u v=q := by
  have d : ∀ k, Digit ((base a.P).B k) (z k) := fun k => cz k.1 k.2
  obtain ⟨b,h⟩ := r.full i (w,r.target p z q)
  obtain ⟨t,x,y,e₁,e₂,e₃,l,v,s,f⟩ :=
    a.R.cover z d i e b j (a.requests z) (Nat.le_trans (a.short z) enough)
  have fields : r.data ⟨i,t⟩=(w,r.target p z q) := by
    change r.split i (a.R.aux i t)=_
    rw [e₂,h]
  have aux := congrArg Prod.fst fields
  have prof : r.profile ⟨i,t⟩=r.target p z q := congrArg Prod.snd fields
  have lock : (r.layer p).locks ⟨i,t⟩=(r.layer p).code q := congrArg (fun b => b.2.2) prof
  obtain ⟨u,v',l',m,h⟩ := (r.layer p).split ⟨i,t⟩ q cq lock
  obtain ⟨al,ar⟩ := a.grant l v s f
  refine ⟨t,x,y,u,v',e₁,aux,e₃,?_,?_,s,h⟩
  · unfold left
    erw [prof]
    exact ⟨al,l'⟩
  · unfold right
    erw [prof]
    exact ⟨ar,m⟩

theorem valid (l : r.left p t x u) (g : r.right p t y v) :
    a.safe (valSum x y) ∧ (r.layer p).legal (valSum u v) ∧
    a.allEnds (valSum x y)=(r.profile t).1 ∧
    (r.layer p).slab.edges (valSum u v)=(r.profile t).2.1 := by
  refine ⟨fun i j => (a.R.agree l.1.1 g.1.1).1 ⟨i,j⟩,
    (r.layer p).good l.2.1 g.2.1,a.reads l.1 g.1,(r.layer p).read l.2 g.2⟩

end Payload
end
end GSH.LowPulse

