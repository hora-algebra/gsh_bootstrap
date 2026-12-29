module

public import GSH.Counter.Faces

@[expose] public section

/-!
No agreement needed. After the neutral digit the effective carry
is still at most two, so every subsequent comparison can be
read with bounded cyclic error.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


namespace Face
variable {f g : Face}

def carry (s : Scale) (f g : Face) := (f.u+g.u)/s.M
def drum (s : Scale) (f g : Face) := f.carry s g+f.a+g.a-10*((f.u+g.u)%s.M)-s.Q/2

theorem delta (s : Scale) (f g : Face) (z : Int) :
    s.delta (f.sum s g z)=f.drum s g+s.Q*(f.pos s+g.pos s+z*s.Z*s.J) := by
  rw [Scale.delta,stack,weight,drum,carry]
  omega

theorem check (s : Scale) (f g : Face) (z : Int) :
    s.check (f.sum s g z)=f.drum s g%s.Q := by
  rw [Scale.check,delta,Int.add_mul_emod_self_left]

theorem index (s : Scale) (f g : Face) (z : Int) :
    s.index (f.sum s g z)=f.drum s g/s.Q+(f.pos s+g.pos s+z*s.Z*s.J) := by
  rw [Scale.index,delta,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.qp)]

theorem theta (s : Scale) (f g : Face) (z : Int) :
    s.theta (f.sum s g z)=(f.drum s g/s.Q+(f.l+g.l))/s.J+f.group s g z := by
  rw [Scale.theta,index,pos_sum,←Int.add_assoc,Int.add_mul_ediv_left _ _ (Int.ne_of_gt s.compPos)]

theorem comparison (s : Scale) (f g : Face) (z : Int) :
    s.comparison (f.sum s g z)=(f.drum s g/s.Q+(f.l+g.l))%s.J := by
  rw [Scale.comparison,index,pos_sum,←Int.add_assoc,Int.add_mul_emod_self_left]

theorem L.smallCarry (h : f.L s) (e : g.R s) :
    -2≤f.carry s g ∧ f.carry s g≤2 := by
  have := h.bot
  have := h.neck
  have := e.bot
  have := e.neck
  have := s.gate.middle
  have := s.cp
  unfold carry
  constructor
  · rw [Int.le_ediv_iff_mul_le s.mp]; omega
  · rw [Int.ediv_le_iff_le_mul s.mp]; omega

theorem L.smallDrum (h : f.L s) (e : g.R s) :
    -2≤f.drum s g/s.Q ∧ f.drum s g/s.Q≤2 := by
  obtain ⟨u,v⟩ := h.smallCarry e
  have := h.nonneg
  have := h.small
  have := e.nonneg
  have := e.small
  have := s.gate.middle
  have := s.gate.high
  have := s.cp
  obtain ⟨a,b⟩ := Ordinary.rem s.mp (f.u+g.u)
  unfold drum
  constructor
  · rw [Int.le_ediv_iff_mul_le s.qp]; omega
  · rw [Int.ediv_le_iff_le_mul s.qp]; omega

theorem L.closeTop (h : f.L s) (e : g.R s) (z : Int) :
    -4≤s.theta (f.sum s g z)-f.group s g z ∧ s.theta (f.sum s g z)-f.group s g z≤4 := by
  rw [theta,Int.add_sub_cancel]
  obtain ⟨u,v⟩ := h.smallDrum e
  have := h.comp
  have := h.below
  have := e.comp
  have := e.below
  have := s.jp
  constructor
  · rw [Int.le_ediv_iff_mul_le s.compPos]; omega
  · rw [Int.ediv_le_iff_le_mul s.compPos]; omega

end Face
end GSH.Counter

