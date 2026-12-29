module

public import GSH.Mix.AgeWindows

@[expose] public section

/-!
Full count tests (15.1), (15.4), (15.5) across shifts by any number
of pads. In these formulas a tested digit is an ordinary mixed-radix
digit of the comparison section. Neither n nor the shift is required
to be positive.
-/

set_option autoImplicit false
namespace GSH.Mix.Gates
open GSH.Mix.Carry

variable {C M Q x n z L : Int}

theorem Core.pad (h : Core C M Q) (x z : Int) :
    canonical C M Q (x+M*Q*z)=canonical C M Q x+z := by
  unfold canonical
  rw [show x+M*Q*z-20*C=x-20*C+M*(Q*z) by grind]
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt h.mp),Int.add_mul_emod_self_left]
  rw [show (x-20*C)/M+Q*z-10*((x-20*C)%M)-Q/2 =
    ((x-20*C)/M-10*((x-20*C)%M)-Q/2)+Q*z by omega]
  rw [Int.add_mul_ediv_left _ _ (Int.ne_of_gt h.qp)]
  omega

theorem Digit.repeat (d : Digit) (h : d.weight*d.radix∣L) (x z : Int) :
    d.read (x+L*z)=d.read x := by
  obtain ⟨j,e⟩ := h
  unfold read
  rw [e,show x+d.weight*d.radix*j*z=x+d.weight*(d.radix*(j*z)) by grind,
      Int.add_mul_ediv_left _ _ (Int.ne_of_gt d.pos),Int.add_mul_emod_self_left]

end GSH.Mix.Gates

namespace GSH.Mix.Backup.Setup
open GSH.Mix.Carry GSH.Mix.Gates GSH.Mix.Windows GSH.Mix.Guards

variable {T I : Type} (s : Setup T I)
    {q ℓ j r r₀ c n x y Δ z z' L C M Q u A B P Y₀ : Int}

def intrinsic (X : T) (v : Int) :=
  Close s.period v (s.color X) (s.period/100) ∧
    ∀ i, (s.digit i).test (s.F i) (s.gate.G v) 6

def ordinary (v : Int) :=
  (∃ colorPoint, Center s.period colorPoint ∧ Close s.period v colorPoint (s.period/50)) ∧
    ∀ i, (s.digit i).test (s.F i) (s.gate.R v) 12

theorem transfer (X : T) (core : Core C M Q) (correct : s.gate=core.asGate)
    (periodic : P=M*Q*L) (aligned : s.period∣P)
    (digits : ∀ i, (s.digit i).weight*(s.digit i).radix∣L) (x z : Int) :
    s.intrinsic X (x+z*P) ↔ s.intrinsic X x := by
  have eq : ∀ i, (s.digit i).read (s.gate.G (x+z*P))=
      (s.digit i).read (s.gate.G x) := by
    intro i
    rw [correct]
    change (s.digit i).read (canonical C M Q _)=(s.digit i).read (canonical C M Q x)
    rw [periodic,show x+z*(M*Q*L)=x+M*Q*(L*z) by grind,core.pad]
    exact (s.digit i).repeat (digits i) (canonical C M Q x) z
  have mod : Close s.period (x+z*P) x 0 := by
    obtain ⟨k,eq⟩ := aligned
    rw [eq,show x+z*(s.period*k)=x+(z*k)*s.period by grind]
    exact (Close.refl _ _).offset _
  have e : (∀ i, (s.digit i).test (s.F i) (s.gate.G (x+z*P)) 6) ↔
           (∀ i, (s.digit i).test (s.F i) (s.gate.G x) 6) := by
    unfold Digit.test
    exact forall_congr' (fun i => by rw [eq])
  unfold intrinsic
  rw [e]
  exact and_congr_left (fun _ =>
    ⟨fun h => by simpa using mod.symm.trans h,
     fun h => by simpa using mod.trans h⟩)

theorem genuine (X : T) (core : Core C M Q) (correct : s.gate=core.asGate)
    (room : 1000*(7*Δ)≤s.period) (size : 7*Δ≤C)
    (pq : 0<q) (start : -6*Δ≤ℓ-j ∧ ℓ-j≤6*Δ)
    (tail : 0≤r-c ∧ r-c≤Δ) (count : x=star c ℓ q)
    (age : x=10*C+u+M*A+M*Q*B) (body : 0≤u ∧ u<C)
    (mode : A=10*u ∨ A=0)
    (base : Close s.period x (s.color X) (s.period/1000))
    (honest : ∀ i, s.F i ((s.digit i).read B)) :
    s.intrinsic X (star r j q) := by
  have b := terminal pq start tail count
  refine ⟨real_color room (by omega) base,?_⟩
  have eq : s.gate.G (star r j q)=B := by
    rw [correct]
    change canonical C M Q (star r j q)=B
    have stable := core.stable (δ:=star r j q-x) x age body mode (by omega)
    rwa [show x+(star r j q-x)=star r j q by omega] at stable
  intro i
  rw [eq]
  exact ⟨_,honest i,(Close.refl _ _).mono (by decide)⟩

theorem earlier_ordinary (X : T)
    (room : 1000*Δ≤s.period) (size : Δ≤s.gate.D)
    (pq : 0<q) (short : -Δ≤c-j ∧ c-j≤Δ)
    (active : s.intrinsic X (star r j q)) : s.ordinary (star r c q) := by
  have rel := Windows.compare (r:=r) pq short
  exact ⟨⟨_,s.centered X,ordinary_color room rel active.1⟩,
    fun i => s.gate.ordinary_reject _ (active.2 i) (by omega) (by omega)⟩

theorem ordinary_replacement {c' P₀ Z : Int}
    (room : 1000*Y₀≤s.period) (size : Y₀≤s.gate.D)
    (margins : 1000*Δ≤Y₀) (ageRoom : Y₀≤Z)
    (bound : n≤1002*P₀) (pos : 0<P₀)
    (b : Bounds ℓ j r r₀ q Δ n) (band : Extra ℓ c' r₀ q Δ n x y)
    (short : -Δ≤c-j ∧ c-j≤Δ)
    (lost : s.ordinary (star r c q)) :
    -1≤x ∧ x≤Z ∧ 0≤y ∧ y≤1500*P₀ ∧ s.backup y := by
  obtain ⟨lo,hi,left,right,_,_,l,h⟩ :=
    b.backup band short margins ageRoom bound pos
  obtain ⟨⟨colorPoint,center,color⟩,digits⟩ := lost
  obtain ⟨u,v⟩ := safe_band center s.pos room (color.mono (by omega)) (y:=y) (by omega)
  exact ⟨lo,hi,left,right,u,v,fun i =>
    (s.digit i).pass (k:=0)
      (s.gate.ordinary_backup (y:=y) _ (digits i) (by omega) (by omega))
      (by omega) (by omega) (by decide)⟩

theorem earlier_positive (X F : T) {e t d : Int} {priv : T → Int}
    (radius : 1000*(7*Δ)≤s.period) (enough : 7*Δ≤s.gate.D)
    (later : Proposal s.marks priv t X A)
    (previous : Lift s.marks priv e F B)
    (relative : d=t-e)
    (b : Bounds ℓ j r r₀ q Δ n)
    (ages : n=x+y+z*P)
    (active : s.intrinsic X (star r j q-z*P))
    (actual : Close s.period x (s.color F) (s.period/1000))
    (letters : ∀ i, s.allowance i F ((s.digit i).read (s.gate.G x))) :
    s.marks.smallVeto (s.check y) d := by
  rw [relative]
  have cl := later.global.sub previous.global
  have near := through_pads b ages
  exact s.earlier X F cl enough radius (by omega) active.1 active.2 actual letters

end GSH.Mix.Backup.Setup
