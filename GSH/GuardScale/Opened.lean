module

public import GSH.GuardScale.Physical

@[expose] public section

/-!
Opening a chosen position at its actual high angular name.
The two openings have individual predicates. Their total
at any genuine agreement is the real canonical guard vector.
-/
set_option autoImplicit false
namespace GSH.GuardScale
noncomputable section
open Classical GuardBook Pack Pinning
variable {A P R E L : Type} {w : Schema A P R} {n k : Nat} {τ : Int}
    {G : Config E n τ} {B : Assembly G L k}

namespace Binding
variable (H : Binding G w) (B : Assembly G L k)
    {x y z α β a b : Int} {t : B.T}
variable {u v : B.W.P.Arm} {l r l' r' : Field B A P R}
variable {q q' : B.F.Tag}


structure West (q : B.F.Tag) (x : Int) (l : Field B A P R) : Prop where
  witness : ∃ u : B.W.P.Arm, Scaled.tag u=q ∧ B.W.P.physical u=x ∧
    B.W.P.left u ∧ H.Left B u.t u.g l

structure East (q : B.F.Tag) (y : Int) (r : Field B A P R) : Prop where
  witness : ∃ v : B.W.P.Arm, Scaled.tag v=q ∧ B.W.P.physical v=y ∧
    B.W.P.right v ∧ H.Right B v.t v.g r

theorem west_exists (v : B.F.L q x) : ∃ l, H.West B q x l := by
  obtain ⟨u,e,k,m⟩ := v
  obtain ⟨l,g⟩ := H.stripL B (t:=u.t) m.1.1.1.1
  exact ⟨l,⟨u,e,k,m.1.1,g⟩⟩

theorem east_exists (v : B.F.R q y) : ∃ r, H.East B q y r := by
  obtain ⟨u,e,k,m,_⟩ := v
  obtain ⟨r,g⟩ := H.stripR B (t:=u.t) m.1.1.1
  exact ⟨r,⟨u,e,k,m.1,g⟩⟩

variable {B H}

theorem West.summand (v : H.West B q x l) : (H.W B).element x l := by
  obtain ⟨u,_,rfl,e,k⟩ := v.witness
  exact H.cellL B e k

theorem East.summand (v : H.East B q x r) : (H.W B).element x r := by
  obtain ⟨u,_,rfl,e,k⟩ := v.witness
  exact H.cellR B e k

theorem West.key (v : H.West B q x l) : (H.key B q.1).Left w.toScale l := by
  obtain ⟨u,rfl,_,_,k⟩ := v.witness
  exact k.1

theorem East.key (v : H.East B q x r) : (H.key B q.1).Right w.toScale r := by
  obtain ⟨u,rfl,_,_,k⟩ := v.witness
  exact k.1

theorem together (v : H.West B q x l) (u : H.East B q y r) :
    valSum l r=(H.W B).digits (x+y) := by
  obtain ⟨f,rfl,rfl,d,h⟩ := v.witness
  obtain ⟨g,e,rfl,t,k⟩ := u.witness
  have same := Scaled.same.mp e.symm
  exact H.total B d t same.1 (FineSignal.Coupling.fine d t same).1 h k

theorem West.exact (v : H.West B q x l) (e : H.West B q a l')
    (late : (B.F.info q).1≠.inner) : l=l' := by
  obtain ⟨f,b,xg,t,k⟩ := v.witness
  obtain ⟨g,c,yg,s,r⟩ := e.witness
  have left : f.t=q.1 := congrArg Prod.fst b
  have right : g.t=q.1 := congrArg Prod.fst c
  rw [left] at k
  rw [right] at r
  have none : q.1.1≠Scaled.inner n := fun h => late ((B.is_inner _).mp h)
  have eq := lower_same k.2.2.2 r.2.2.2
    ((k.2.2.1 none).trans (r.2.2.1 none).symm) G.fp
  exact Window.same_left v.key e.key (congrArg (fun t => t%(H.W B).order) eq)

theorem West.native {a : A} (v : H.West B q x l) (e : H.West B q y l')
    (yes : (H.key B q.1).native a) :
    (∀ o, l (.inl o)=l' (.inl o)) ∧ ∀ f, panel l a f=panel l' a f := by
  by_cases eq : (B.F.info q).1=.inner
  · have pin {z : Int} {l : Field B A P R} (o : H.West B q z l) :
        Pins (H.memo B q.1) l := by
      obtain ⟨u,j,_,_,h⟩ := o.witness
      rw [show u.t=q.1 from congrArg Prod.fst j] at h
      exact h.2.1 ((B.is_inner _).mpr eq)
    exact Window.native v.key e.key (pin v) (pin e) yes
  · rw [v.exact e eq]
    exact ⟨fun _ => rfl,fun _ => rfl⟩

end Binding
end
end GSH.GuardScale

