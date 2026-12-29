module

public import GSH.Wiring.Position

@[expose] public section

/-!
A simultaneous positive allocation, including the angular
prescriptions, all low congruences and the two earlier-right
vetoes. The cost is four concrete copies independently of
the clocks and alphabets.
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

def copy (S : Station K G) (t : S.tag) := S.B.G.copy t.1.1 t.1.2

theorem allocate (C₁ : Harness C₀ π) (step : Int) (R₀ : Pilot.Registry S.tag num S.F.N)
    (s t₀ : Screen) (name : Call p M V) (assign : S.tag → Int → Int → Y)
    (b : Field N j L num x z left ℓ r m)
    (fit : 9<c) (p₀ : Mix.Period.Least j.q g)
    (fresh : j.q≤L.Q → ¬N.backup m) (few : Mix.Small Δ 2) :
    S.allocation R₀ L π.B step j.q π.d x z ℓ r left g name
      (Ready C₁ N R₀ j g x z left r m step s t₀ name assign Δ) 4 := by
  obtain ⟨d,k⟩ := choose (D:=D) N j L x z r m s t₀ name fresh
  have avoid := (CountClock.Machine.sparing R₀.book few).image (copy S)
  intro α da use a table
  obtain ⟨_,_,phase⟩ := pattern p₀ use
  obtain ⟨j₀,param,code,copies⟩ := preliminary C₀ phase k
  refine ⟨j₀,param,0,0,code,⟨Int.le_refl _,G.pos⟩,?_⟩
  intro draft req
  refine ⟨_,avoid,?_⟩
  intro i live t u y key _ ok
  have spared : CountClock.Machine.spared R₀.book Δ t := by
    apply byContradiction
    exact fun v => live ⟨t,v,key.2.1⟩
  have good : Digit S.F.N u := by
    have hl : 10000*S.width<u := ok.large
    have hs : 1000*u<S.F.N := ok.short
    have := S.width_bounds
    exact ⟨by omega,by omega⟩
  exact request C₁ step assign b (copies _ _ _ _ _ _ _ key) fit da good spared table

theorem shifted (C₁ : Harness C₀ π) (s t₀ : Screen) (assign : S.tag → Int → Int → Y)
    (b : Field N j L num x z left ℓ r m)
    (fit : 9<c) (fresh : j.q≤L.Q → ¬N.backup m) (few : Mix.Small Δ 2)
    (common : Pilot.Common a₀ π.d K.τ num) (base : Pilot.Basis (B:=S.B) R₀ step π.B)
    (stretch : Orbit.Stretch L f g j.q π.d ℓ r)
    (space : 3*(L.k+j.q)≤δ) (wide : π.d≤Clock.trigger δ)
    (aligned : L.Q<j.q → L.enters j.q g left)
    (pt : PowerTrials.Point S.B z)
    (W : Pinning.Assembly.Protection S.B veto display) (long : S.F.N≤step)
    (room : 4+reserve n L.k<G.copies) :
    Nonempty (clock.Spares J₀.requests f δ π.d 0
      (S.readyFar J₀ veto display f g x z (S.F.lev K.n).L j.q L .positive
        (Ready C₁ N R₀ j g x z left r m step s t₀ J₀.call assign Δ))) :=
  S.shifted common base b.runway stretch space wide aligned pt W long room
    (allocate C₁ step R₀ s t₀ J₀.call assign b fit stretch.least fresh few)

end
end GSH.Wiring
