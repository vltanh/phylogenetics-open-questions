seed = 4817
seqfile = synthetic.phy
Imapfile = map.txt
jobname = joint
speciesdelimitation = 0
speciestree = 0
species&tree = 3 A B C
              2 2 2
              ((A,B),C);
phase = 0 0 0
usedata = 1
nloci = 2
model = GTR
clock = 1
locusrate = 1 0 0 5 dir
alphaprior = 5 5 4
thetaprior = gamma 2 200
tauprior = gamma 2 70
finetune = 1
print = 1 1 0 0 1
burnin = 600
sampfreq = 2
nsample = 120
