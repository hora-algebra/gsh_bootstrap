module

public import GSH.CountSupply.Bodies

@[expose] public section

/-!
Availability of low agreements with all prescribed data.
All but nine concrete copies survive independently of the
width and all early auxiliary choices.
-/
set_option autoImplicit false
namespace GSH.CountClock
noncomputable section
open Classical Counter
variable {D E H X U : Type} {c : Nat}
    {n m u v w x y z q a b ξ η : Int}
variable {p : Plan E H X} {v₀ : Name D E H}
    {d : D} {e : E} {h : H} {j : X}

namespace Machine
variable (M : Machine p D U c)
    {t t' : M.T}
variable {M} {l l' w w' : M.Arm}
variable {r : Ticket p D U} {i : Fin 2} {k : Fin c}
    {α β : M.Piece} {x₀ y₀ : M.Vector}


structure Diagonal (M : Machine p D U c) (n z : Int) (v : Name D E H)
    (l w : M.Arm) : Prop extends M.Pair l w where
  primary : M.name l.tag=v
  total : n=l.face.age M.s+w.face.age M.s+z*M.s.period

def Deep (M : Machine p D U c) (n : Int) (l w : M.Arm) :=
  1000≤M.s.theta n → 490*M.s.base<l.face.age M.s ∧ 490*M.s.base<w.face.age M.s ∧
    490<l.face.top ∧ 490<w.face.top

theorem Diagonal.contact (g : M.Diagonal n z v₀ l w) :
    M.Contact n z (.long l) (.long w) :=
  ⟨g.left,g.right,g.total⟩

theorem Diagonal.other (g : M.Diagonal n z v₀ l w) : M.name w.tag=v₀ := by
  rw [←g.same,g.primary]

theorem capRule (s : M.Selected n v₀ r t α β) (wide : 200≤M.s.theta n)
    (near : M.far t=false) :
    capped (M.stamps.first (M.s.fold n) t)=(M.data t).cap.val := by
  have f := (M.s.folded n wide).1
  have h := s.fstamp
  rw [near] at h
  rw [s.data,s.plan.cap,upper]
  unfold Marks.farAt at h
  unfold Marks.first
  rw [ite_eq_right (by simp at h;exact Int.not_lt_of_ge h),Int.max_eq_right (by omega)]

theorem Issued.low (v : M.Issued n (.inl (d,e)) r t α β x₀ y₀)
    (wide : 200≤M.s.theta n) :
    ∃ l w, l.tag=t ∧ M.Diagonal n (M.s.pads n) (.inl (d,e)) l w ∧ M.Deep n l w := by
  let a := M.stamps.first (M.s.fold n) t
  let l := M.sender n t α x₀ a
  let w := M.receiver n t α β y₀ (M.s.fold n-a)
  have low : M.low t := ⟨d,e,v.name⟩
  obtain ⟨lo,hi⟩ := v.low_lead low
  obtain ⟨k,j⟩ := M.window.boundL v.west.1
  obtain ⟨u,r'⟩ := M.window.boundR v.east.1
  obtain ⟨f,g,_,sum,more⟩ := M.stamps.low (s:=M.s) n (M.lead t α)
    (M.window.enc x₀) (M.window.enc y₀) t wide lo hi k j u r' v.cells v.active
  have ff : l.face.U M.s M.stamps t (M.far t) := by rw [v.toSelected.fstamp];exact f
  have gg : w.face.V M.s M.stamps t (M.far t) := by rw [v.toSelected.fstamp];exact g
  have ok₁ : M.Left l := by
    refine ⟨v.clean,v.lhs,v.west,rfl,rfl,fun _ _ _ => ff,?_,?_⟩
    · intro i j _ b
      exact capRule v.toSelected wide b
    · intro h q
      change M.name t=.inr h at q
      rw [v.name] at q;cases q
  have ok₂ : M.Right w := by
    refine ⟨v.clean,v.rhs,v.safe,v.east,v.tail _,rfl,Selected.shift,fun _ _ _ => gg,?_⟩
    intro h q
    change M.name t=.inr h at q
    rw [v.name] at q;cases q
  exact ⟨l,w,rfl,⟨⟨ok₁,ok₂,rfl⟩,v.name,sum.symm⟩,more⟩

end Machine
end
end GSH.CountClock

