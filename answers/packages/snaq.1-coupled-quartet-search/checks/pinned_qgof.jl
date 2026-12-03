using PhyloNetworks, QuartetNetworkGoodnessFit, Test

t = log(2.0)
net = readnewick("(((#H1:$t::0.25,A:$t):$t,(#H2:$t::0.4,B:$t):$t):$t," *
                 "(((E:$t)#H1:$t::0.75,C:$t):$t,((F:$t)#H2:$t::0.6,D:$t):$t):$t);")
expected = Dict(
0 => [
    5/6 1/12 1/12
    35/48 7/96 19/96
    17/30 19/60 7/60
    2/3 5/48 11/48
    37/60 7/24 11/120
    11/24 101/240 29/240
    13/96 49/96 17/48
    13/30 2/15 13/30
    53/480 7/24 287/480
    23/192 257/480 331/960
    7/48 25/48 1/3
    5/12 7/60 7/15
    53/480 107/480 2/3
    53/480 7/15 203/480
    47/240 41/60 29/240
],
1 => [
    5/6 1/12 1/12
    35/48 7/96 19/96
    17/30 19/60 7/60
    2/3 5/48 11/48
    37/60 7/24 11/120
    11/24 101/240 29/240
    13/96 49/96 17/48
    13/30 2/15 13/30
    53/480 7/24 287/480
    23/192 257/480 331/960
    7/48 25/48 1/3
    5/12 7/60 7/15
    53/480 107/480 2/3
    53/480 7/15 203/480
    47/240 41/60 29/240
],
)
for rho in (0.0, 1.0)
    rows, taxa = network_expectedCF(net; inheritancecorrelation=rho, showprogressbar=false)
    @test taxa == ["A", "B", "C", "D", "E", "F"]
    for i in 1:4-1, j in i+1:4, k in j+1:5, l in k+1:6
        @test count(q -> collect(q.taxonnumber) == [i, j, k, l], rows) == 1
    end

    sorted = sort(rows; by=q -> Tuple(q.taxonnumber))
    @test length(sorted) == 15
    @test all(isapprox(collect(q.data), expected[rho][i,:]; atol=1e-12, rtol=1e-10)
              for (i,q) in enumerate(sorted))
end
println("30 quartet rows agree with pinned QuartetNetworkGoodnessFit")
