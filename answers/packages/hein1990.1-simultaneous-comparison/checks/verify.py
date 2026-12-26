from itertools import product

from compare import Graph, clause_graph, compare, word_graph


def words(n):
    return (''.join(w) for m in range(n+1) for w in product('01', repeat=m))


def edit(s, t):
    prev = list(range(len(t)+1))
    for a in s:
        row = [prev[0]+1]
        for j, b in enumerate(t, 1):
            row.append(min(row[-1]+1, prev[j]+1, prev[j-1]+(a!=b)))
        prev = row
    return prev[-1]


def main():
    graphs = [word_graph(s) for s in ['', '0', '10']]
    graphs.append(Graph([[('0', 1), ('1', 1)], [('1', 2)], []], {1, 2}))
    total = 0
    for k in range(1, 4):
        for gs in product(graphs, repeat=k):
            languages = [g.words() for g in gs]
            bound = sum(max(map(len, lang)) for lang in languages)
            scores = {z: sum(min(edit(z, x) for x in lang) for lang in languages)
                      for z in words(bound)}
            opt = min(scores.values())
            actual, output = compare(gs, '01')
            assert actual == opt and output.words() == {z for z in scores if scores[z]==opt}
            total += 1
    clauses = [[(0,False)], [(0,True)], [(1,True)], [(0,True),(1,False)],
               [(0,True),(0,False)]]
    cases = 0
    for k in range(1, 4):
        for cs in product(clauses, repeat=k):
            gs = [clause_graph(2, c) for c in cs]
            values = {z: sum(not any(z[i]==str(int(b)) for i,b in c) for c in cs)
                      for z in map(''.join, product('01', repeat=2))}
            opt = min(values.values())
            cost, out = compare(gs, '01')
            assert cost == opt and out.words() == {z for z in values if values[z]==opt}
            cases += 1
    print(f'{total} full product languages and {cases} Max-SAT instances verified.')


if __name__ == '__main__':
    main()
