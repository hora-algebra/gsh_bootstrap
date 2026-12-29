module

public import GSH.Ages.Residual

@[expose] public section

/-!
Only a fixed cap is used in top communication, except for
the one distinguished terminal stage. Large far-mode tops
are checked by the right alone using the mark of the tag.
-/
set_option autoImplicit false
namespace GSH.Counter
variable {A D E H : Type} {s : Scale}
    {x y z n m a b u v t r k ξ η : Int}


def terminal (s : Scale) (m : Int) := decide (m=s.Z-1)
def capped (m : Int) := min m 100000
def classify (s : Scale) (m : Int) := (terminal s m,capped m)

theorem capped_add (a b : Int) (x : 0≤a) (y : 0≤b) :
    capped (a+b)=capped (capped a+capped b) := by unfold capped;omega

theorem classified (s : Scale) (n m : Int) (e : classify s n=classify s m) :
    (n=s.Z-1 ↔ m=s.Z-1) ∧
    (90≤n ↔ 90≤m) ∧ (200≤n ↔ 200≤m) ∧ (n≤2000 ↔ m≤2000) := by
  simp only [classify,terminal,capped,Prod.mk.injEq] at e
  obtain ⟨a,b⟩ := e
  refine ⟨?_,by omega⟩
  exact ⟨fun h => of_decide_eq_true (a.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (a.trans (decide_eq_true h))⟩

/-- The top allowance at Z−11 needs its own bit in far mode. -/
def classifyTop (s : Scale) (m : Int) := (decide (m≤s.Z-11),classify s m)

theorem bounded_top (s : Scale) (n m : Int) (e : classifyTop s n=classifyTop s m) :
    (n≤s.Z-11 ↔ m≤s.Z-11) ∧ (n=s.Z-1 ↔ m=s.Z-1) ∧
    (90≤n ↔ 90≤m) ∧ (200≤n ↔ 200≤m) ∧ (n≤2000 ↔ m≤2000) := by
  obtain ⟨a,b⟩ := Prod.mk.inj e
  refine ⟨?_,classified s n m b⟩
  exact ⟨fun h => of_decide_eq_true (a.symm.trans (decide_eq_true h)),
    fun h => of_decide_eq_true (a.trans (decide_eq_true h))⟩

namespace Face.Match
variable {f g : Face} {d : Bool} {m₀ : Mode} {I : Type} {r₀ : Marks I s.Z} {i : I}

theorem high_top (h : Match s m₀ f g) (l : f.HighL s m₀) (r : g.HighR s d m₀)
    (z : Int) :
    s.stage (f.sum s g z)=if m₀=.ordinary then g.top else s.Z-1 := by
  have := r.top
  have := s.zp
  rw [h.stage,l.zero,Int.zero_add,Int.emod_eq_of_lt (by omega) (by omega)]

theorem far_top (h : Match s .ordinary f g) (l : f.U s r₀ i true) (z : Int) :
    s.stage (f.sum s g z)=(r₀.mu i+g.top)%s.Z := by
  have e : f.top=r₀.mu i := l.mark
  rw [h.stage,e,ite_eq_left rfl]

theorem near_top (h : Match s .ordinary f g) (l : f.U s r₀ i false)
    (r : g.V s r₀ i false) (z : Int) :
    classifyTop s (s.stage (f.sum s g z))=(true,false,capped (capped f.top+capped g.top)) := by
  have a : 100≤f.top ∧ 100*f.top≤35*s.Z := l.mark
  have b : 100≤g.top ∧ 100*g.top≤35*s.Z := r.mark
  have := s.zp
  rw [h.stage,ite_eq_left rfl,Int.emod_eq_of_lt (by omega) (by omega),
    ←capped_add _ _ (by omega) (by omega)]
  simp [classifyTop,terminal,classify,show f.top+g.top≤s.Z-11 by omega,
     show f.top+g.top≠s.Z-1 by omega]

theorem low_top (h : Match s .ordinary f g) (l : f.U s r₀ i d)
    (r : g.V s r₀ i d) (z₀ : 0≤z) :
    200≤s.theta (f.sum s g z) := by
  have := l.top
  have := r.top
  have := Int.mul_nonneg z₀ (Int.le_of_lt s.turns)
  rw [h.top,ite_eq_left rfl,group]
  omega

end Face.Match
end GSH.Counter

