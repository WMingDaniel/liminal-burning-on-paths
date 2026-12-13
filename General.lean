import PathGame
namespace PathGame
noncomputable section
open Classical
variable {n k t x y z i j m h : Nat} {U V H R : Region}

-- A vertex is deep if no existing fire can reach it in t spreads.
def Deep (n t : Nat) (U : Region) (i : Nat) :=
  i < n ∧ ∀ j, j < n → j ≤ i+t → i ≤ j+t → U j

theorem deepBack (xn : x < n) (d : Deep n t (live n U x) i) :
    Deep n (t+1) U i ∧ (x+t+1 < i ∨ i+t+1 < x) := by
  have a := d.1
  have b : ∀ j, j < n → j ≤ i+(t+1) → i ≤ j+(t+1) → U j ∧ j ≠ x := by
    intro j jn l r
    by_cases e : j ≤ i+t ∧ i ≤ j+t
    · have v := d.2 j jn e.1 e.2
      exact ⟨v.1,v.2.1⟩
    obtain ⟨p,pn,pl,pr,pj⟩ : ∃ p, p<n ∧ p≤i+t ∧ i≤p+t ∧ adj p j := by
      by_cases g : j ≤ i
      · exact ⟨j+1,by omega,by omega,by omega,.inr rfl⟩
      exact ⟨j-1,by omega,by omega,by omega,.inl (by omega)⟩
    have s := d.2 p pn pl pr
    exact ⟨s.2.2.2 _ jn pj,fun f => s.2.2.1 (f ▸ pj)⟩
  refine ⟨⟨a,fun j jn l r => (b j jn l r).1⟩,?_⟩
  apply Classical.byContradiction
  intro e
  exact (b x xn (by omega) (by omega)).2 rfl

theorem rankLe (U : Region) (l : i ≤ j) : count i U ≤ count j U := by
  induction j with
  | zero => have : i=0 := (by omega); subst i; omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; omega
    have := ih (by omega)
    rw [count]
    omega

theorem segment (l : i ≤ j) (u : ∀ a, i ≤ a → a < j → U a) :
    count j U = count i U + (j-i) := by
  induction j with
  | zero => have : i=0 := (by omega); subst i; omega
  | succ j ih =>
    by_cases e : i=j+1
    · subst i; omega
    have a := ih (by omega) (fun a b c => u a b (by omega))
    have b := u j (by omega) (by omega)
    rw [count,if_pos b]
    omega

theorem rankAt (a : t < count n U) : ∃ i, i < n ∧ U i ∧ count i U = t := by
  induction n with
  | zero => simp [count] at a
  | succ n ih =>
    by_cases b : t < count n U
    · obtain ⟨i,l,u,e⟩ := ih b
      exact ⟨i,by omega,u,e⟩
    rw [count] at a
    split at a
    · exact ⟨n,by omega,by assumption,by omega⟩
    omega

theorem tailMono (s : Sub V U) (a : i ≤ n) :
    count n V + count i U ≤ count n U + count i V := by
  induction n with
  | zero => have : i=0 := (by omega); subst i; omega
  | succ n ih =>
    by_cases e : i=n+1
    · subst i; omega
    have := ih (by omega)
    have := s n
    simp only [count]
    split <;> split <;> first | omega | solve_by_elim [False.elim]

-- We only need to cover a suffix in survivor order. A source at
-- the median of the next group eliminates it from the deep set.
theorem shrink (v : Valid n U) (a : U x)
    (r : count x U = count n U - ((t+1)*(t+1)+(t+1)+1))
    (inv : ∀ i, Deep n (t+1) U i → count n U ≤ count i U + (t+2)*(t+2))
    (d : Deep n t (live n U x) i) :
    count n (live n U x) ≤ count i (live n U x) + (t+1)*(t+1) := by
  obtain ⟨b,e⟩ := deepBack (v _ a) d
  have sz := inv i b
  rw [Nat.succ_mul, Nat.mul_succ] at sz
  have xn := v _ a
  have inn := d.1
  have tr := tailMono (V:=live n U x) subLive (show i ≤ n by omega)
  rcases e with l|l
  · have p := segment (U:=U) (i:=i-(t+1)) (j:=i) (by omega)
      (fun j hj q => b.2 j (by omega) (by omega) (by omega))
    have h := rankLe U (i:=x+1) (j:=i-(t+1)) (by omega)
    rw [count,if_pos a] at h
    omega
  · have p := segment (U:=U) (i:=i) (j:=i+t+2) (by omega)
      (fun j hj q => b.2 j (by omega) (by omega) (by omega))
    have := rankLe U (i:=i+t+2) (j:=x) (by omega)
    omega

theorem cleanup (v : Valid n U) (empty : ∀ i, ¬ H i)
    (inv : ∀ i, Deep n t U i → count n U ≤ count i U + (t+1)*(t+1)) :
    Win n k t U H := by
  induction t generalizing U H with
  | zero =>
    by_cases sz : 0 < count n U
    · obtain ⟨i,l,u,e⟩ := rankAt sz
      have d : Deep n 0 U i := ⟨l, by
        intro j _ a b
        have : j=i := by omega
        exact this.symm ▸ u⟩
      have := inv i d
      exact tiny (by omega)
    exact tiny (by omega)
  | succ t ih =>
    by_cases sz : 0 < count n U
    · right
      intro R o
      obtain ⟨x,_,u,r⟩ := rankAt (n:=n) (U:=U) (t:=count n U - ((t+1)*(t+1)+(t+1)+1)) (by omega)
      have er : ∀ j, ¬ R j := fun j f => empty j (o.1 j f)
      refine ⟨x,u,er x,ih (validLive v) (fun j h => er j h.2) ?_⟩
      intro i d
      exact shrink v u r inv d
    exact tiny (by omega)

theorem stepTwo (v : Valid n U) (a : U x) (sz : 2 ≤ count n U) :
    count n (live n U x) + 2 ≤ count n U := by
  by_cases h : 0 < count n (live n U x)
  · obtain ⟨i,hi,li⟩ := somePt h
    obtain ⟨r,f,lr,nf,hf,rf⟩ := edge li gone hi (v _ a)
    have uf := lr.2.2.2 _ hf rf
    have xf : x ≠ f := by
      intro e
      subst f
      exact lr.2.2.1 rf
    exact gain2 v subLive a uf xf gone nf
  omega

theorem revealStep (v : Valid n U) (s : Sub H U) (o : Offer n k H R)
    (pos : 0 < k) (sz : 2 ≤ count n U) :
    ∃ x, U x ∧ ¬ R x ∧ count n (rest n U R x) ≤ count n H - (k+1) := by
  obtain ⟨i,u,r⟩ := available s o pos (by omega)
  have eq := o.2
  have progress : ∀ x y, U x → ¬ R x → R y → ¬ live n U x y →
      count n (rest n U R x) ≤ count n H - (k+1) := by
    intro x y _ _ ry no
    have := strict (U:=R) (V:=rest n U R x) (fun _ a => a.2)
      (v _ (s _ (o.1 _ ry))) ry (fun l => no l.1)
    omega
  by_cases left : 0 < count n R
  · obtain ⟨j,jn,rj⟩ := somePt left
    obtain ⟨a,b,ra,nb,bn,ab⟩ := edge rj r jn (v _ u)
    by_cases ub : U b
    · exact ⟨b,ub,nb,progress b a ub nb ra (near ab)⟩
    exact ⟨i,u,r,progress i a u r ra (boundary bn ub ab)⟩
  have := mono (n:=n) (V:=rest n U R i) (U:=R) (fun _ a => a.2)
  exact ⟨i,u,r,by omega⟩

theorem phases (pos : 0 < k) (v : Valid n U) (s : Sub H U)
    (fuel : count n H ≤ m*(k+1)) (size : count n U ≤ 2*m+(t+1)*(t+1)) :
    Win n k (t+m) U H := by
  induction m generalizing U H with
  | zero =>
    simp only [Nat.zero_mul,Nat.mul_zero,Nat.zero_add] at fuel size
    rw [Nat.add_zero]
    apply cleanup v (nonePt (fun i a => v i (s i a)) (by omega : count n H = 0))
    intro i _
    omega
  | succ m ih =>
    by_cases a : count n U ≤ 1
    · exact tiny a
    right
    intro R o
    obtain ⟨x,u,r,b⟩ := revealStep v s o pos (by omega)
    have := stepTwo v u (by omega)
    rw [Nat.succ_mul] at fuel
    exact ⟨x,u,r,ih (validLive v) subRest (by omega) (by omega)⟩

-- Any positive cleanup budget h works if h^2 covers the remainder.
theorem generalUpper (pos : 0 < k) (hp : 0 < h)
    (fuel : n ≤ m*(k+1)) (size : n ≤ 2*m+h*h) : Can n k (m+h) := by
  cases h with
  | zero => omega
  | succ t =>
    refine ⟨by omega,?_⟩
    rw [show m+(t+1)-1=t+m by omega]
    exact phases pos (fun _ a => a) (fun _ a => a)
      (by rw [fullCount]; exact fuel) (by rw [fullCount]; exact size)

#print axioms generalUpper

theorem leastCan (g : Can n k t) : ∃ b, Exact n k b ∧ b ≤ t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃ a, a < t ∧ Can n k a
    · obtain ⟨a,l,h⟩ := e
      obtain ⟨b,x,y⟩ := ih a l h
      exact ⟨b,x,by omega⟩
    exact ⟨t,⟨g,fun b h => Nat.le_of_not_lt fun l => e ⟨b,l,h⟩⟩,Nat.le_refl _⟩

theorem divBounds (n a : Nat) (p : 0 < a) :
    (n/a)*a ≤ n ∧ n < (n/a+1)*a := by
  have h := Nat.div_add_mod n a
  have := Nat.mod_lt n p
  rw [Nat.mul_comm a] at h
  rw [Nat.succ_mul]
  omega

theorem budget {D : Nat} (dp : 0 < D) (sz : (4*D)*(2*D) ≤ n) :
    ∃ h, 0 < h ∧ n ≤ h*h ∧ (h+1)*D ≤ n := by
  let h := n/(2*D)
  obtain ⟨a,b⟩ : h*(2*D) ≤ n ∧ n < (h+1)*(2*D) := divBounds n _ (by omega)
  have l : 4*D ≤ h := by
    apply Nat.le_of_not_lt
    intro f
    have := Nat.mul_le_mul_right (2*D) (show h+1 ≤ 4*D by omega)
    omega
  have big := Nat.mul_le_mul_left h l
  rw [← Nat.mul_assoc, Nat.mul_comm h 4, Nat.mul_assoc] at big
  rw [Nat.succ_mul] at b
  rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at a b
  have c := Nat.mul_le_mul_right D (show 1 ≤ h by omega)
  rw [Nat.one_mul] at c
  refine ⟨h,by omega,by omega,?_⟩
  rw [Nat.succ_mul]
  omega

-- Integer epsilon formulation: eventually
-- 1 ≤ b(n,k)*(k+1)/n ≤ 1 + 1/d, for every positive precision d.
-- No division or rounding occurs in this statement.
theorem asymptotic (pos : 0 < k) :
    ∀ d : Nat, 0 < d → ∃ N : Nat, ∀ n : Nat, N ≤ n →
      ∃ b, Exact n k b ∧ n ≤ b*(k+1) ∧ d*(b*(k+1)-n) ≤ n := by
  intro d dp
  let D := d*(k+1)
  have pd : 0 < D := Nat.mul_pos dp (by omega)
  refine ⟨(4*D)*(2*D),?_⟩
  intro n sz
  obtain ⟨h,hp,hs,hd⟩ := budget pd sz
  let q := n/(k+1)
  obtain ⟨a,c⟩ : q*(k+1) ≤ n ∧ n < (q+1)*(k+1) := divBounds n _ (by omega)
  have g := generalUpper (m:=q+1) (n:=n) pos hp (by omega) (by omega)
  obtain ⟨b,e,l⟩ := leastCan g
  refine ⟨b,e,?_,?_⟩
  · have lo := lower e.1
    have bp := e.1.1
    have f : b*(k+1) = (b-1)*(k+1)+(k+1) := by
      rw [← Nat.succ_mul, show (b-1).succ=b by omega]
    omega
  · have ub := Nat.mul_le_mul_right (k+1) l
    rw [Nat.add_mul, Nat.succ_mul] at ub
    have le : b*(k+1)-n ≤ (h+1)*(k+1) := by rw [Nat.succ_mul]; omega
    have t := Nat.mul_le_mul_left d le
    rw [Nat.mul_left_comm] at t
    exact Nat.le_trans t hd

#print axioms asymptotic

theorem twoPerStep (pos : 0 < k) (v : Valid n U) (s : Sub H U)
    (sz : count n U ≤ 2*t+1) : Win n k t U H := by
  induction t generalizing U H with
  | zero => exact tiny (by omega)
  | succ t ih =>
    by_cases a : count n U ≤ 1
    · exact tiny a
    right
    intro R o
    obtain ⟨x,u,r⟩ := available s o pos (by omega)
    have := stepTwo v u (by omega)
    exact ⟨x,u,r,ih (validLive v) subRest (by omega)⟩

theorem exactOne (hn : 0 < n) : Exact n 1 (n/2+1) := by
  constructor
  · refine ⟨by omega,?_⟩
    exact twoPerStep (by decide) (fun _ a => a) (fun _ a => a) (by rw [fullCount]; omega)
  · intro b h
    have := lower h
    have := h.1
    omega

def proposed (n k : Nat) := (n+k)/(k+1)+k/2

theorem evenCounterexample (hm : 0 < m) : ¬ Can (2*m) 1 (proposed (2*m) 1) := by
  intro a
  have b := (exactOne (n:=2*m) (by omega)).2 _ a
  unfold proposed at b
  omega

theorem proposedTwo (hn : 0 < n) : ∃ b, Exact n 2 b ∧ b ≤ proposed n 2 := by
  refine ⟨_,exactTwo hn,?_⟩
  unfold twoValue proposed
  split <;> omega

#print axioms exactOne
#print axioms evenCounterexample
#print axioms proposedTwo
end
end PathGame

