import OMAReductions.R_oeis_a164735_R1_H2_R1

/-! Each exceptional phase has a fixed outer and inner column pair. The middle
columns come in runs whose lengths are the three independent parameters. -/
namespace ExceptionalKaprekar
open OMA.S_oeis_a164735
private abbrev Hist := Fin 10 → ℕ
private abbrev Pair := ℕ × ℕ
private def gap (p : Pair) := p.2 - p.1
private def neg : List Pair → List ℕ
  | [] => []
  | p::ps => (10-gap p) :: ps.map (fun d => 9-gap d)
private def pos : List Pair → List ℕ
  | [] => []
  | p::ps => (gap p-1) :: ps.map gap
private def bag (h : Hist) := ∑ i : Fin 10, Multiset.replicate (h i) i.val
private def out (h : Hist) :=
  let ds := (bag h).sort (· ≤ ·)
  Nat.ofDigits 10 ds - Nat.ofDigits 10 ds.reverse
private def step (h : Hist) (i : Fin 10) := (Nat.digits 10 (out h)).count i.val
private def asc (p q : Pair) (m : List Pair) :=
  let ps := p :: (m ++ [q])
  ps.map Prod.fst ++ ps.reverse.map Prod.snd
private def word (p q : Pair) (m : List Pair) :=
  ((10-gap p) :: (m.map (fun d => 9-gap d) ++ [9-gap q])) ++
    ((gap q-1) :: (m.reverse.map gap ++ [gap p]))

private theorem value (p q : Pair) (m : List Pair)
    (legal : ∀ t ∈ p :: (m ++ [q]), t.1 < t.2 ∧ t.2 < 10) :
    Nat.ofDigits 10 (word p q m) =
    Nat.ofDigits 10 (asc p q m) - Nat.ofDigits 10 (asc p q m).reverse := by
  have hh := KaprekarHistogram.value_column_word (p :: (m ++ [q])) 0 0 legal (by simp) (by decide)
  change Nat.ofDigits 10 (neg (p :: (m ++ [q])) ++ ([] ++ pos (p :: (m ++ [q])).reverse)) = _ at hh
  change _ = Nat.ofDigits 10 (asc p q m) - Nat.ofDigits 10 (asc p q m).reverse at hh
  simpa [word,neg,pos,List.reverse_append,List.map_append,List.append_assoc] using hh

private theorem sorted_hist (h : Hist) (xs : List ℕ) (hs : xs.Pairwise (· ≤ ·))
    (hb : ∀ d ∈ xs, d < 10) (hc : ∀ i : Fin 10, xs.count i.val = h i) :
    (bag h).sort (· ≤ ·) = xs := by
  have eqbag : bag h = (xs : Multiset ℕ) := by
    apply Multiset.ext.mpr
    intro d
    simp only [bag,Multiset.count_sum',Multiset.count_replicate,Multiset.coe_count]
    by_cases hlt : d < 10
    · let j : Fin 10 := ⟨d,hlt⟩
      change (∑ i : Fin 10, if i.val = j.val then h i else 0) = xs.count j.val
      simp only [Fin.val_inj, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact (hc j).symm
    · have he (i : Fin 10) : i.val ≠ d := fun e => hlt (e ▸ i.isLt)
      simp [he, List.count_eq_zero_of_not_mem (fun hd => hlt (hb d hd))]
  rw [eqbag,Multiset.coe_sort]
  exact List.mergeSort_eq_self (· ≤ ·) hs

private theorem phase (h k : Hist) (p q : Pair) (m : List Pair) (n : ℕ)
    (legal : ∀ t ∈ p :: (m ++ [q]), t.1 < t.2 ∧ t.2 < 10)
    (hs : (asc p q m).Pairwise (· ≤ ·))
    (hb : ∀ d ∈ asc p q m, d < 10) (hc : ∀ i : Fin 10, (asc p q m).count i.val = h i)
    (hd : ∀ d ∈ word p q m, d < 10) (ht : ∀ i : Fin 10, (word p q m).count i.val = k i)
    (hw : (word p q m).length = n) :
    step h = k ∧ numDigits (out h) = n := by
  have hp := (legal p (by simp)).1
  have hout : out h = Nat.ofDigits 10 (word p q m) := by
    unfold out
    rw [sorted_hist h _ hs hb hc, value p q m legal]
  have last : ∀ hn : word p q m ≠ [], (word p q m).getLast hn ≠ 0 := by
    intro hn
    simpa [word,List.append_assoc,gap] using (Nat.sub_ne_zero_of_lt hp)
  have digits := Nat.digits_ofDigits 10 (by decide) (word p q m) hd last
  rw [← hout] at digits
  have nz : out h ≠ 0 := by
    intro e
    rw [e,Nat.digits_zero] at digits
    simp [word] at digits
  exact ⟨funext (fun i => by simpa [step,digits] using ht i), by simp [numDigits,nz,digits,hw]⟩

private def A (a b c : ℕ) : Hist := ![1,a,0,b+1,c+2,c+1,b+2,0,a+1,0]
private def B (a b c : ℕ) : Hist := ![1,c,a+2,b+1,0,0,b+1,a+1,c+2,0]
private def C (a b c : ℕ) : Hist := ![0,0,c+2,b+1,a+1,a+1,b+2,c,1,0]

private theorem phaseA (a b c : ℕ) : step (A a b c) = B a b c ∧
    numDigits (out (A a b c)) = 8+2*(a+b+c) := by
  let m : List Pair := List.replicate a (1,8) ++ List.replicate (b+1) (3,6) ++ [(4,6)] ++ List.replicate c (4,5)
  apply phase _ _ (0,8) (4,5) m
  · norm_num [m,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.pairwise_append,
      List.pairwise_cons,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [asc,m,A,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · norm_num [word,m,gap,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [word,m,gap,B,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · simp [word,m]
    omega

private theorem phaseB (a b c : ℕ) : step (B a b c) = C a b c ∧
    numDigits (out (B a b c)) = 8+2*(a+b+c) := by
  let m : List Pair := List.replicate c (1,8) ++ [(2,8)] ++ List.replicate (a+1) (2,7) ++ List.replicate b (3,6)
  apply phase _ _ (0,8) (3,6) m
  · norm_num [m,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.pairwise_append,
      List.pairwise_cons,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [asc,m,B,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · norm_num [word,m,gap,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [word,m,gap,C,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · simp [word,m]
    omega

private theorem phaseC (a b c : ℕ) : step (C a b c) = A a b c ∧
    numDigits (out (C a b c)) = 8+2*(a+b+c) := by
  let m : List Pair := List.replicate c (2,7) ++ [(2,6)] ++ List.replicate (b+1) (3,6) ++ List.replicate a (4,5)
  apply phase _ _ (2,8) (4,5) m
  · norm_num [m,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.pairwise_append,
      List.pairwise_cons,List.forall_mem_cons,List.forall_mem_append,List.forall_mem_replicate]
    repeat' apply And.intro
    all_goals (intros; omega)
  · norm_num [asc,m,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [asc,m,C,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · norm_num [word,m,gap,List.reverse_append,List.map_append,List.map_replicate,List.forall_mem_cons,
      List.forall_mem_append,List.forall_mem_replicate]
    intros
    omega
  · intro i
    fin_cases i <;> norm_num [word,m,gap,A,List.reverse_append,List.map_append,List.map_replicate,
      List.count_append,List.count_cons,List.count_replicate,Fin.isValue]
  · simp [word,m]
    omega

theorem realization : OMA.R_oeis_a164735_R1_H2_R1.H2 := by
  intro a b c
  obtain ⟨hab,wa⟩ := phaseA a b c
  obtain ⟨hbc,wb⟩ := phaseB a b c
  obtain ⟨hca,wc⟩ := phaseC a b c
  have nab : B a b c ≠ A a b c := by
    intro e
    have hh := congrFun e 2
    change a+2=0 at hh
    omega
  have nbc : C a b c ≠ B a b c := by
    intro e
    have hh := congrFun e 0
    contradiction
  have nca : A a b c ≠ C a b c := by
    intro e
    have hh := congrFun e 0
    contradiction
  change ∀ h : Hist, (h = A a b c ∨ h = B a b c ∨ h = C a b c) →
    step (step (step h))=h ∧ step h≠h ∧
    numDigits (out (step (step h)))=8+2*(a+b+c) ∧ numDigits (out h)=8+2*(a+b+c) ∧
    numDigits (out (step h))=8+2*(a+b+c)
  intro h hh
  rcases hh with rfl | rfl | rfl <;> simp only [hab,hbc,hca,wa,wb,wc,nab,nbc,nca,ne_eq,
    not_false_eq_true, and_self]

end ExceptionalKaprekar

theorem OMA.solution : OMA.R_oeis_a164735_R1_H2_R1.H2 := ExceptionalKaprekar.realization
