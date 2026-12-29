module

public import GSH.Dispatch.Late

@[expose] public section

/-!
The periodic interval and all of its placement margins
follow from the far answer at the selected late level.
In particular the interval is independent of any fine
remainder and of all the later physical requests.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed Mixed.PacketSpec
open scoped Classical
noncomputable section
variable {A M V H : Type} {T : Avoider.Action A M V} {p : Param}
  {U : Beacon.Tables p} {n : Nat} {D : Beacon.Ports U n}
open Pulse High Scan Pinning PowerTrials
variable {E : Type} {K : Service T p} {P : Config E K.n K.τ}
  {a z x y r ρ δ m : Int} {f h : High.Line A}
namespace Station
variable (S : Station K P) (c : Calls p M V H K.n)
  {i : In p V} {o : Out p M V} {t t' : S.tag} {point : Option H}
variable {L : Orbit.Lamp A} {a₀ : Orbit.Factors L} {C : Clock D a₀}
  {J : Instructions D M V} {j : P.J} {family : Family K.n}
  {veto display : Int → Prop} {W : Assembly.Protection S.B veto display}
  {d b u l q κ o : Int} {g : High.Line A} {a₁ : P.B}
  {point₀ : PowerTrials.Point S.B z}
  {draft : S.B.Draft z (.ordinary family) j a₁ u}
  {plan : S.selected c j (shift f x) z family}
open Mix.Period

def zone (x y : Int) := x≤y ∧ y≤x+S.F.N

structure Room (L : Orbit.Lamp A) (f : High.Line A) (x d δ : Int) : Prop where
  dense : ∀ i, i<K.n → L.k+3*L.b ≤ (S.F.lev (i+1)).d
  fit : S.F.N ≤ d
  wide : 10*d≤δ
  marks : ∀ y, S.zone x y → L.definedAt f y

theorem Room.pd {S : Station K P} (h : S.Room L f x d δ) : 0<d :=
  Int.lt_of_lt_of_le S.F.toFrame.positive h.fit

theorem Room.narrow {S : Station K P} (h : S.Room L f x d δ) :
    Clock.Narrow L f d δ (S.zone x) := by
  have := h.fit
  have := h.pd
  have := h.wide
  refine ⟨h.marks,?_,?_⟩
  · unfold zone;intros;omega
  unfold zone Clock.trigger
  intros
  omega

theorem massive (i : Fin K.n) :
    let v := S.F.lev (i.val+1)
    0 < v.d ∧ 100*v.d<v.G ∧ 100*v.G<v.W ∧ v.W<S.F.N := by
  have := S.F.level (i:=i.val+1) i.isLt
  rcases S.F.strong i.isLt with ⟨⟨_,_,_,_,_,_⟩,_,_,_,_,_,_,_,_,_,_,_,_⟩
  simp only
  omega

theorem periodic (room : S.Room L f x d δ)
    (plan : S.selected c j (shift f x) z family) (last : family.late=true) :
    ∃ q g l r, Orbit.Stretch L f g q d l r ∧ 3*(L.k+q)≤δ ∧ q≤Clock.trigger δ ∧
       ∀ o, Pilot.Collar S.B L family x o q l r d := by
  let i := family.h
  let v := S.F.lev (i.val+1)
  obtain ⟨h,u,pq,sm,per,same⟩ :=
    GSH.Late.band (High.spec S.G.Z (shift f x) z) i.isLt (plan.far last)
  obtain ⟨q,pos,e,min⟩ :=
    Mix.Runs.earliest (P:=fun a => Periodic a u) (l:=1) ⟨h,by omega,per⟩
  have le : q≤h := Int.le_of_not_gt (fun bad => min h (by omega) bad per)
  have least : Least q u := ⟨pos,e,fun t p w => Int.le_of_not_gt (fun b => min t p b w)⟩
  have v₀ : h≤v.d-1 := sm
  have b : 0<v.d ∧ 100*v.d<v.G ∧ 100*v.G<v.W ∧ v.W<S.F.N := S.massive i
  have b₀ : L.k+3*L.b≤v.d := room.dense _ i.isLt
  have := L.kp
  have := L.bp
  have := room.fit
  have := room.wide
  refine ⟨q,shift u (-x),x+98*v.G,x+(v.W+2*v.G),
    ⟨Orbit.primitive least _,by omega,?_,?_⟩,by omega,?_,?_⟩
  · intro j lo hi
    have eq := same (j-x) (by change 98*v.G≤j-x;omega) (by change j-x<v.W+2*v.G;omega)
    unfold shift at *
    rwa [show x+(j-x)=j by omega,show j-x= -x+j by omega] at eq
  · intro _
    exact ⟨x+100*v.G,by omega,by omega,room.marks _ ⟨by omega,by omega⟩⟩
  · unfold Clock.trigger
    omega
  intro o
  have spread (y : Int) (w : Physical.Band S.F.toFrame family o y) :
      100*v.G<y ∧ y<v.W := by
    obtain ⟨_,lo,_,h,hi⟩ := w
    simp only [High.Frame.band,last,ite_true] at h
    exact ⟨Int.lt_of_lt_of_le (show 100*v.G<y-o from h.1) (by omega),hi⟩
  exact ⟨show q<v.d by omega,last,
    fun y w => by have := spread y w;omega,
    fun y w => by have := spread y w;omega,
    fun y z a b => by have := spread y a;have := spread z b;omega⟩

end Station
end
end GSH.Dispatch
