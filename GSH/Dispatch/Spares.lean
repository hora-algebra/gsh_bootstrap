module

public import GSH.Dispatch.Resting

@[expose] public section

/-!
Obtain a whole array of separated physical spares before
the tests for near low targets. Classification into marked
and unmarked periodic stretches uses the least period.
-/
set_option autoImplicit false
namespace GSH.Dispatch
open Mixed.PacketSpec Beacon Orbit Tuning Mix.Residues
open scoped Classical
noncomputable section
variable {A M V : Type} {p : Param} {U : Tables p} {n : Nat} {D : Ports U n}
    {L : Lamp A} {a : Factors L} {f g : High.Line A} {d b c z t j k ε q l r δ : Int}
namespace Clock
variable (C : Clock D a) {v : Fin n → D.Request} {x : Fin n → Int}
  {h : Int} {marker : Int → Prop}

structure Spares (v : Fin n → D.Request) (f : High.Line A) (δ d j : Int)
    (Q : Fin n → Int → Prop) where
  spot : Fin n → Int
  separate : Channel.Separate L.k spot
  pass : ∀ s, L.tests d j f (spot s)
  taken : ∀ s, Q s (spot s)
  calibrated : ∀ s, C.ready (v s) δ (L.right f) (spot s)
  centers : C.range v f δ spot

variable {Q : Fin n → Int → Prop} {E : Int → Prop}

theorem ordinary (h : Narrow L f d δ E)
    (all : ∀ t, (∀ y, distant L f δ E y → y=t) →
      ∀ s, many n L.k (fun c => Q s c ∧ C.fixed (v s) c t ∧
         C.ready (v s) δ (L.right f) c ∧ L.tests d L.m f c)) :
    Nonempty (C.Spares v f δ d L.m Q) := by
  obtain ⟨t,ref⟩ := reference h
  obtain ⟨x,sep,ok⟩ := together (Int.le_of_lt L.kp) (all t ref)
  exact ⟨x,sep,fun s => (ok s).2.2.2,fun s => (ok s).1,fun s => (ok s).2.2.1,
    .inl ⟨t,fun s => (ok s).2.1⟩⟩

theorem repetitive (S : Stretch L f g q d l r) (space : 3*(L.k+q)≤δ)
    (all : ∀ s, many n L.k (fun c => Q s c ∧ l+L.k+q≤c ∧ c+L.k≤r ∧
        (C.demand (v s) (limit L q δ)).Passes d j f c)) :
    Nonempty (C.Spares v f δ d j Q) := by
  obtain ⟨x,sep,ok⟩ := together (Int.le_of_lt L.kp) all
  have bound : limit L q δ ≤ trigger δ := by
    unfold limit trigger
    split
    · have := L.kp;have := S.least.1;omega
    · exact Int.le_refl _
  have use (s : Fin n) := C.accepts (v s) bound (ok s).2.2.2
  exact ⟨x,sep,fun s => (use s).2,fun s => (ok s).1,fun s => (use s).1,
    C.periodic S space (fun s => (ok s).2.1) (fun s => (ok s).2.2.1)
      (fun s => (ok s).2.2.2)⟩

end Clock
end
end GSH.Dispatch
