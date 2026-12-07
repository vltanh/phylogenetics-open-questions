from fibres import classify, rank_bound, distances, path_lengths


def capped(r):
    graph = [set() for _ in range(8+4*r)]
    def edge(a,b):
        graph[a].add(b)
        graph[b].add(a)
    edge(0,2)
    edge(1,2)
    previous=2
    for i in range(r):
        a,b,c,d=range(3+4*i,7+4*i)
        for u,v in [(previous,a),(a,b),(a,c),(b,c),(b,d),(c,d)]:
            edge(u,v)
        previous=d
    p,a,b,c,d=range(3+4*r,8+4*r)
    for u,v in [(previous,p),(p,a),(p,b),(a,c),(a,d),(b,c),(b,d),(c,d)]:
        edge(u,v)
    return graph


def run():
    assert classify(1, 3, 'shortest', []) == 1
    assert classify(1, 3, 'full', [], exact=True) == 0
    assert classify(2, 3, 'full', [[3, 3]]) == 0
    assert classify(2, 3, 'full', [[4, 4]]) == 'infinite'
    assert classify(2, 3, 'full', [[4, 4, 4]]) == 0
    for k in (3,4,7):
        for mode in ('shortest','full'):
            assert classify(2,k,mode,[[1]]) == 1
            for d in range(2,7):
                assert classify(2,k,mode,[[d]]) == 'infinite'
            assert classify(3,k,mode,[[2],[2],[2]]) == 1
            assert classify(3,k,mode,[[2],[2],[4]]) == 0
        assert classify(3,k,'shortest',[[3],[3],[3]]) == 1
        assert classify(2,k,'full',[[1,2]]) == 0
    for k in range(3,9):
        assert classify(2,k,'full',[[1]],exact=True) == 0
        assert classify(2,k,'shortest',[[2]],exact=True) == 'infinite'
    for r in range(12):
        graph=capped(r)
        assert [len(s) for s in graph]==[1,1]+[3]*(len(graph)-2)
        assert rank_bound(graph)==3 and distances(graph,0)[1]==2
        assert list(path_lengths(graph,0,1))==[2] and len(graph)==8+4*r
    print('Fibre decisions and cubic caps verified')


if __name__=='__main__':
    run()
