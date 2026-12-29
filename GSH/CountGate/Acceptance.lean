module

public import GSH.CountGate.Loss
public import GSH.Mix.Addresses

@[expose] public section

/-!
Small and large earlier-right prohibitions, with one budget
covering both. The candidate named on a failed comparison is
never identified by its displacement.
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

open Mix
variable {i f : X} {g : Group}

open Addresses
variable {b₀ : Bool} {B : Book X} {F : Option X}

def accept (M : Machine p D U c) (B : Book X) (b₀ : Bool)
    (j : X) (y m : Int) :=
  if b₀ then ¬B.smallVeto (M.banPair y) m else ¬B.largeVeto m j

theorem large_correct (u : M.accept B false j y m)
    (shift : Carry.Close B.order m (B.addr i-B.atOpt F) 0) : some j=F :=
  B.large_safe u shift

theorem small_nonzero (u : M.accept B true j y m) (f : Option X)
    (shift : Carry.Close B.order m (B.addr i-B.atOpt f) 0) :
    B.decode m i f := by
  refine ⟨?_,shift⟩
  intro e
  apply u
  left
  rw [←e] at shift
  simpa [Book.atOpt,value] using shift

theorem small_shifted (u : M.accept B true j y m)
    (shift : Carry.Close B.order m (B.addr i-B.atOpt F) 0) :
    ∃ f, F=some f ∧ ¬M.banPair y i f := by
  have v := small_nonzero u F shift
  cases F with
  | none => exact False.elim (u (.inr (.inl ⟨_,v⟩)))
  | some k => exact ⟨k,rfl,fun e => u (.inr (.inr ⟨_,_,v,e⟩))⟩

theorem small_correct (u : M.accept B true j y m)
    (shift : Carry.Close B.order m (B.addr i-B.atOpt (some (p.tag h))) 0)
    (t : M.trigger n i) (prior : M.Left l) (d : M.name l.tag=.inr h)
    (near : -p.Z≤n-l.face.age M.s-y ∧ n-l.face.age M.s-y≤p.Z) : False := by
  obtain ⟨_,eq,ok⟩ := small_shifted u shift
  rw [←Option.some.inj eq] at ok
  exact ok (positive t prior d near)

def fit (M : Machine p D U c) (n : Int) (b₀ : Bool) (g : Group) :=
  Compare.exclude (M.report n)≠some g ∧ (b₀=true → M.clear n g)

theorem fit_choice (avail : b₀=true → ¬M.backup n) : ∃ g, M.fit n b₀ g := by
  cases b₀ with
  | false =>
    obtain ⟨g,k⟩ := small_avoid (Screen.single (Compare.exclude (M.report n))) (by decide)
    exact ⟨g,k,by intro e;contradiction⟩
  | true =>
    obtain ⟨g,k⟩ := clear_choice (avail rfl)
    exact ⟨g,k.1,fun _ => k⟩

theorem accepted (s : M.fit n b₀ g)
    (u : M.Left l) (d : M.name l.tag=.inr h) (e : p.exposed h=g) (eq : l.face.age M.s+y=n)
    (shift : Carry.Close B.order m (z-B.addr (p.tag h)) 0) (free : ¬B.loss z 0 (p.tag h)) :
    M.accept B b₀ (p.tag h) y m := by
  unfold accept
  split
  · intro lost
    obtain ⟨i,_,r⟩ := B.exceptional shift lost free
    exact (s.2 ‹_›).2 _ _ _ u d e eq i r
  · exact fun k => free (B.large_loss shift k)

def spared (B : Book X) (z : Int → Prop) (i : X) := ∀ t, z t → ¬B.loss t 0 i

theorem sparing (B : Book X) {z : Int → Prop} (few : Mix.Small z 2) :
    Mix.Small (fun i => ¬spared B z i) 4 := by
  apply (few.bind (r:=fun t => B.loss t 0) (fun t _ => B.two t B.pos)).implies
  intro i f
  obtain ⟨t,k⟩ := not_forall.mp f
  obtain ⟨d,r⟩ := not_imp.mp k
  exact ⟨t,d,not_not.mp r⟩

end Machine
end
end GSH.CountClock
