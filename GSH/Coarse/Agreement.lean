module

public import GSH.Coarse.Diagonals

@[expose] public section

/-!
Reading exact relative caps, and projecting upper caps to a phase
when the left block is only known in residue. For a correct
decomposition no extra guard decomposition needs to be guessed
during a signed calculation.
-/
set_option autoImplicit false
namespace GSH.Coarse.Place
open GSH.Ordinary Pack Stages Multiple

variable {s k c : Nat} {δ : Int} {E : Fin s → Type} {D : Demand s}
    {G : Dispatch E D δ k c} {P : Place G}
    {t u : P.T} {a b a' α α' β z ε L q : Int}

theorem exact_cap (l : P.L t α a) (l' : P.L t α' a') (r : P.R t β b)
    (pos : 0<L) (link : P.W.top t.1 ∣ L) :
    (a+b)%L-a=(a'+b)%L-a' := by
  obtain ⟨g,x,l,rfl⟩ := l
  obtain ⟨h,z,o,rfl⟩ := l'
  obtain ⟨v,_,x',y,_,actual,right,_,hit,seen⟩ := r
  have first := change l actual right g v hit seen
  have second := change o actual right h v hit seen
  exact right_cap (upper (P.W.top_pos _) pos link (first.2.trans second.2.symm))

theorem before (P : Place G) (l : P.L t α a) (low : L ∣ P.W.q t.1) :
    a%L=(P.bias t+α)%L := by
  obtain ⟨_,x,_,rfl⟩ := l
  unfold value
  rw [Int.add_right_comm,Int.add_emod,
    Int.emod_eq_zero_of_dvd (Int.dvd_trans low (Int.dvd_mul_right _ _)),
    Int.add_zero,Int.emod_emod]

theorem residue (l : P.L t α a) (l' : P.L t α' a')
    (low : L∣P.W.q t.1) (link : q∣L) (eq : α%q=α'%q) (b : Int) :
    ((a+b)%L)%q=((a'+b)%L)%q := by
  have left := before P l (Int.dvd_trans link low)
  have other := before P l' (Int.dvd_trans link low)
  rw [Int.emod_emod_of_dvd _ link,Int.emod_emod_of_dvd _ link,
      Int.add_emod a,Int.add_emod a',left,other,
      Int.add_emod (P.bias t),Int.add_emod (P.bias t) α',eq]

theorem realize (P : Place G) (ok : Digit P.W.N z)
    (i : Fin s) (e : E i) (d : D i (past G.part i)) (v : Fin c)
    (js : List (Pos G.part)) (len : js.length≤k) :
    ∃ t : (G.part i).T, ∃ x y,
      (G.label i t).1=e ∧ G.aux i t=d ∧ G.copy i t=v ∧
      G.L ⟨i,t⟩ x ∧ G.R ⟨i,t⟩ y ∧ valSum x y=P.W.decode z ∧
      (∀ j ∈ js, ∀ x', G.L ⟨i,t⟩ x' → x' j=x j) ∧
      ∀ α β : Int, (P.guard ⟨i,t⟩).L α → (P.guard ⟨i,t⟩).R β → z%P.Q=α+β →
        ∃ a b, P.L ⟨i,t⟩ α a ∧ P.R ⟨i,t⟩ β b ∧ a+b=z := by
  obtain ⟨t,x,y,lab,aux,copy,left,right,eq,fix⟩ :=
    G.cover (P.W.decode z) (P.W.legal z) i e d v js len
  refine ⟨t,x,y,lab,aux,copy,left,right,eq,fix,?_⟩
  intro α β g h hit
  let p := P.value ⟨i,t⟩ x+α
  have sum : p+(z-p)=z := by omega
  refine ⟨p,z-p,⟨g,x,left,rfl⟩,⟨h,α,x,y,g,left,right,?_⟩,sum⟩
  rw [show P.value ⟨i,t⟩ x+α+(z-p)=z from sum]
  exact ⟨ok,hit,eq.symm⟩

end GSH.Coarse.Place
