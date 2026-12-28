function [HA,options,params,stateField,inputField,changeSpeed] = smallCar(~)
% the car of CORA's initCar on a small grid, with the outputs that carReach asks for (initCar itself
% returns no params): 4 cells of position, 2 of velocity in [8, 16] m/s, 2 inputs, one step of 0.5 s
[HA,o,~,~,changeSpeed] = initCar(5);
% of its options only those that the current reach accepts
options = struct('timeStep',o.timeStep,'taylorTerms',o.taylorTerms,'zonotopeOrder',o.zonotopeOrder, ...
    'tensorOrder',o.tensorOrder,'alg',o.alg,'guardIntersect',o.guardIntersect,'enclose',{{'box'}});
params.tStart = 0; params.tFinal = o.tFinal; params.startLoc = 1; params.finalLoc = 0;
stateField = partition([0 20; 8 16],[4; 2]);
inputField = partition([-1 1],2);
end
