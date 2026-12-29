module

public import GSH.Wiring.Request

@[expose] public section

/-!
The local assertions on an issued position. The sheet of
residue requests has disappeared from Ready. Its only role
is in making the different lifts simultaneously.
-/
set_option autoImplicit false
namespace GSH.Wiring
noncomputable section
open Classical Mixed Mixed.PacketSpec Setup Dispatch Necklaces CountClock
variable {A M V P R I J H E X Y : Type} {T : Avoider.Action A M V} {p : Param}
    {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
    {K : Service T p} {c : Nat}
variable {G : Pinning.Config E K.n K.τ} {S : Station K G}
    {f g : High.Line A} {q v x y z Q d u r δ m ℓ : Int}

variable {C : Equipment S D Q} {π : Plan J H S.tag}
    {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {clock : Clock D a₀}
    {J₀ : Instructions D M V} {role : Physical.Role K.n}
    {veto display : Int → Prop} {Δ : Int → Prop}
variable {h : H} {k b left α Z e num step : Int} {t : S.tag}

variable {C₀ : Equipment S D L.Q}
    {N : CountClock.Machine π I Y c} {j : Pitch π} {R₀ : Pilot.Registry S.tag num S.F.N}
    {C₁ : Harness C₀ π} {s t₀ : Screen} {aux : Y}
    {a₁ w₁ : N.Arm} {k₀ : Nat} {H₀ : Header D M V}

variable {name : Call p M V}
    {φ : Option (Necklaces.Name L.Q A × Stamp L.Q)} {o : Option (Stamp L.Q)}
    {C₂ : Field N j L num x z left ℓ r m}

variable {assign : S.tag → Int → Int → Y} {schedule : S.tag → Int → S.tag → Int}
    {w : Int}

structure Flight {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (R₀ : Pilot.Registry S.tag num S.F.N) (j : Pitch π)
    (g : High.Line A) (x z left r m step : Int)
    (s t₀ : Screen) (name : Call p M V) (assign : S.tag → Int → Int → Y)
    (Δ : Int → Prop) (t : S.tag) (u w α e : Int) (h : H)
    (a₁ w₁ : N.Arm) : Prop where
  issued : Armed C₀ N j g x z left r m α s t₀ name t
  supplied : ∃ v, Request C₁ N j x left m u α v (assign t u α) t h a₁ w₁
  phase : Digit j.q α
  nominal : Digit S.F.N u
  forward : 0<e
  lift : Mix.Guards.Lift R₀.book R₀.m e t u
  amount : w=u+e*step
  actual : N.Placement j a₁ h x u (e*step) (x+w) left α
  legal : Pattern L j.q g (x+w) α (C₀.params t).lamp (C₀.offset t)
  colors : N.sufficient j (r-(x+w))
    (if π.plain t then none else some (π.informed t).1) (C₀.label t).banned
  exempt : ∀ v d, Δ v → Mix.Carry.Close R₀.book.order d (v-R₀.book.addr t) 0 →
    N.accept R₀.book (decide (j.q≤L.Q)) t (w₁.face.age N.s) d

def Ready {C₀ : Equipment S D L.Q} {π : Plan J H S.tag}
    (C₁ : Harness C₀ π) (N : CountClock.Machine π I Y c)
    (R₀ : Pilot.Registry S.tag num S.F.N) (j : Pitch π)
    (g : High.Line A) (x z left r m step : Int)
    (s t₀ : Screen) (name : Call p M V) (assign : S.tag → Int → Int → Y)
    (Δ : Int → Prop) (t : S.tag) (u w : Int) :=
  ∃ α e h a₁ w₁, Flight C₁ N R₀ j g x z left r m step s t₀ name assign Δ t u w α e h a₁ w₁

theorem request (C₁ : Harness C₀ π) (step : Int) (assign : S.tag → Int → Int → Y)
    (b : Field N j L num x z left ℓ r m)
    (a : Armed C₀ N j g x z left r m α s t₀ name t) (space : 9<c)
    (d : Digit j.q α) (w : Digit S.F.N u)
    (spared : CountClock.Machine.spared R₀.book Δ t)
    (table : S.timetable π.B schedule) :
    S.requested R₀ L π.B step j.q π.d x ℓ r left α schedule
      (Ready C₁ N R₀ j g x z left r m step s t₀ name assign Δ) t u := by
  obtain ⟨h,l,p,k⟩ := a.lower C₁ b d w space (schedule t u t) (assign t u α)
  have r₁ := k.offer
  have v := table t u t
  obtain ⟨r₂,r₃⟩ := b.margins d _ _ r₁.exact r₁.start.1 r₁.finish.1
  refine ⟨t,l.face.age N.s,r₁.phase.trans (Int.emod_eq_of_lt v.1 v.2),r₂,r₃,?_⟩
  intro e f eq lift
  have eq' : x+(u+e*step)=left+j.q*l.face.age N.s+α := by rw [←Int.add_assoc];exact eq
  refine ⟨α,e,h,l,p,a,⟨_,k⟩,d,w,f,lift,rfl,?_,a.phase.repeat eq',?_,?_⟩
  · rw [←Int.add_assoc]
    exact k.made _ eq
  · rw [←Int.add_assoc]
    exact k.enough a b d w eq
  · exact fun v d a₀ => k.accepted a _ _ _ (spared v a₀)

end
end GSH.Wiring
